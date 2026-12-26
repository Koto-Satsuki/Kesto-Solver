// Kesto Pathfinder V9.1.
//
// Board: 8x8. Every move (U/D/L/R) pushes ALL blocks one cell in that direction.
// A block that is blocked (wall, board edge, or a blocked block in front of it)
// stays put. The puzzle is solved when every block sits on a target.
//
// State = two signed 32-bit ints (lo = rows 0-3, hi = rows 4-7, one byte per row,
// bit c of a row byte = column c), which matches the old 64-bit bitboard layout
// (cell index = row * 8 + column).

const INF = 10000;
const EXACT_TIME_SHARE = 0.8;           // share of the time limit given to the exact search
const BEAM_WIDTHS = [1500, 6000, 24000, 96000];
const BEAM_MAX_DEPTH = 256;
const BEAM_DIR_ORDER = [1, 3, 0, 2];
const DIR_CHARS = ['U', 'D', 'L', 'R'];  // 0 = up, 1 = down, 2 = left, 3 = right

const packLo = (b) => (b[0] | (b[1] << 8) | (b[2] << 16) | (b[3] << 24)) | 0;
const packHi = (b) => (b[4] | (b[5] << 8) | (b[6] << 16) | (b[7] << 24)) | 0;

function popcountByte(x) {
    let n = 0;
    while (x) { n += x & 1; x >>= 1; }
    return n;
}

// One line of 8 cells moving toward lower (dir 2) or higher (dir 3) indices.
function stepLineBits(bits, walls, dir) {
    let moving = bits & ~walls;

    for (let iter = 0; iter < 8; iter++) {
        let blocked = 0;
        const stationary = bits ^ moving;

        for (let i = 0; i < 8; i++) {
            const bit = 1 << i;
            if ((moving & bit) === 0) continue;

            const next = dir === 2 ? i - 1 : i + 1;
            if (next < 0 || next >= 8) {
                blocked |= bit;
                continue;
            }

            const nextBit = 1 << next;
            if ((walls & nextBit) || (stationary & nextBit)) {
                blocked |= bit;
            }
        }

        if (blocked === 0) break;
        moving ^= blocked;
    }

    let out = bits ^ moving;
    for (let i = 0; i < 8; i++) {
        const bit = 1 << i;
        if ((moving & bit) === 0) continue;
        out |= 1 << (dir === 2 ? i - 1 : i + 1);
    }

    return out & 0xff;
}

// Lookup tables are built lazily, only for the wall patterns a board really uses.
const FORWARD_CACHE = [null, null, new Array(256).fill(null), new Array(256).fill(null)];
const REVERSE_CACHE = [null, null, new Array(256).fill(null), new Array(256).fill(null)];
let COLUMN_LO = null;
let COLUMN_HI = null;

function getForwardTable(dir, wall) {
    let table = FORWARD_CACHE[dir][wall];
    if (!table) {
        table = new Uint8Array(256);
        for (let bits = 0; bits < 256; bits++) {
            table[bits] = (bits & wall) ? bits : stepLineBits(bits, wall, dir);
        }
        FORWARD_CACHE[dir][wall] = table;
    }
    return table;
}

// reverse[result] = every line content that moves into `result`.
function getReverseTable(dir, wall) {
    let table = REVERSE_CACHE[dir][wall];
    if (!table) {
        table = Array.from({ length: 256 }, () => []);
        for (let bits = 0; bits < 256; bits++) {
            if (bits & wall) continue;
            table[stepLineBits(bits, wall, dir)].push(bits);
        }
        REVERSE_CACHE[dir][wall] = table;
    }
    return table;
}

// COLUMN_LO[c][mask] / COLUMN_HI[c][mask] = the board bits (as lo/hi words)
// of a column-c line whose row r is set when bit r of `mask` is set.
function getColumnTables() {
    if (!COLUMN_LO) {
        COLUMN_LO = [];
        COLUMN_HI = [];
        for (let c = 0; c < 8; c++) {
            const lo = new Int32Array(256);
            const hi = new Int32Array(256);
            for (let mask = 0; mask < 256; mask++) {
                let l = 0;
                let h = 0;
                for (let r = 0; r < 8; r++) {
                    if ((mask & (1 << r)) === 0) continue;
                    const bit = r * 8 + c;
                    if (bit < 32) l |= 1 << bit;
                    else h |= 1 << (bit - 32);
                }
                lo[mask] = l;
                hi[mask] = h;
            }
            COLUMN_LO.push(lo);
            COLUMN_HI.push(hi);
        }
    }
    return { lo: COLUMN_LO, hi: COLUMN_HI };
}

// Compact store of visited states with parent links and an open-addressing index.
// The index table stores [lo, hi, id + 1] together, so a lookup touches a single
// cache line instead of three scattered arrays (id + 1 === 0 marks an empty slot).
class StateStore {
    constructor(initialLog2 = 16) {
        this.cap = 1 << initialLog2;
        this.size = 0;
        this.lo = new Int32Array(this.cap);
        this.hi = new Int32Array(this.cap);
        this.parent = new Int32Array(this.cap);
        this.dir = new Uint8Array(this.cap);
        this.depth = new Uint16Array(this.cap);
        this.slots = this.cap * 2;
        this.mask = this.slots - 1;
        this.limit = Math.floor(this.slots * 0.7);
        this.table = new Int32Array(this.slots * 3);
    }

    hash(lo, hi) {
        let h = Math.imul(lo, 0x9E3779B1) ^ Math.imul(hi ^ (hi >>> 15), 0x85EBCA6B);
        h ^= h >>> 16;
        h = Math.imul(h, 0x7FEB352D);
        h ^= h >>> 15;
        return h & this.mask;
    }

    find(lo, hi) {
        const table = this.table;
        let slot = this.hash(lo, hi);
        while (true) {
            const t = slot * 3;
            const id = table[t + 2];
            if (id === 0) return -1;
            if (table[t] === lo && table[t + 1] === hi) return id - 1;
            slot = (slot + 1) & this.mask;
        }
    }

    // The caller guarantees the state is not stored yet.
    add(lo, hi, parent, dir, depth) {
        if (this.size === this.cap) this.growArrays();
        if (this.size + 1 > this.limit) this.growTable();
        const i = this.size++;
        this.lo[i] = lo;
        this.hi[i] = hi;
        this.parent[i] = parent;
        this.dir[i] = dir;
        this.depth[i] = depth;
        this.insert(lo, hi, i + 1);
        return i;
    }

    insert(lo, hi, idPlusOne) {
        const table = this.table;
        let slot = this.hash(lo, hi);
        while (table[slot * 3 + 2] !== 0) slot = (slot + 1) & this.mask;
        const t = slot * 3;
        table[t] = lo;
        table[t + 1] = hi;
        table[t + 2] = idPlusOne;
    }

    growArrays() {
        this.cap *= 2;
        const grown = (Type, old) => { const a = new Type(this.cap); a.set(old); return a; };
        this.lo = grown(Int32Array, this.lo);
        this.hi = grown(Int32Array, this.hi);
        this.parent = grown(Int32Array, this.parent);
        this.dir = grown(Uint8Array, this.dir);
        this.depth = grown(Uint16Array, this.depth);
    }

    growTable() {
        const old = this.table;
        this.slots *= 2;
        this.mask = this.slots - 1;
        this.limit = Math.floor(this.slots * 0.7);
        this.table = new Int32Array(this.slots * 3);
        for (let t = 0; t < old.length; t += 3) {
            if (old[t + 2] !== 0) this.insert(old[t], old[t + 1], old[t + 2]);
        }
    }
}

// Open-addressing set of states with their BFS depth. A state is stored as a
// (lo, hi) pair and the all-zero pair marks an empty slot (a real state always
// holds at least one block). About 10 bytes per slot, no parent pointers: paths
// are rebuilt from the depth labels.
class DepthSet {
    constructor(initialLog2 = 16) {
        this.slots = 1 << initialLog2;
        this.mask = this.slots - 1;
        this.limit = Math.floor(this.slots * 0.75);
        this.keys = new Int32Array(this.slots * 2);
        this.depth = new Uint16Array(this.slots);
        this.count = 0;
    }

    hash(lo, hi) {
        let h = Math.imul(lo, 0x9E3779B1) ^ Math.imul(hi ^ (hi >>> 15), 0x85EBCA6B);
        h ^= h >>> 16;
        h = Math.imul(h, 0x7FEB352D);
        h ^= h >>> 15;
        return h & this.mask;
    }

    // Depth of the state, or -1 when it is not in the set.
    get(lo, hi) {
        const keys = this.keys;
        let slot = this.hash(lo, hi);
        while (true) {
            const t = slot * 2;
            const a = keys[t];
            const b = keys[t + 1];
            if (a === 0 && b === 0) return -1;
            if (a === lo && b === hi) return this.depth[slot];
            slot = (slot + 1) & this.mask;
        }
    }

    // Adds the state when it is new and returns -1; otherwise returns the stored depth.
    insert(lo, hi, depth) {
        if (this.count >= this.limit) this.grow();
        if (depth > 65535 && this.depth.BYTES_PER_ELEMENT === 2) this.depth = new Uint32Array(this.depth);
        const keys = this.keys;
        let slot = this.hash(lo, hi);
        while (true) {
            const t = slot * 2;
            const a = keys[t];
            const b = keys[t + 1];
            if (a === 0 && b === 0) {
                keys[t] = lo;
                keys[t + 1] = hi;
                this.depth[slot] = depth;
                this.count++;
                return -1;
            }
            if (a === lo && b === hi) return this.depth[slot];
            slot = (slot + 1) & this.mask;
        }
    }

    grow() {
        const oldKeys = this.keys;
        const oldDepth = this.depth;
        // Skip one intermediate rehash in high-budget searches.
        this.slots *= this.slots === 2097152 && this.budget >= 4000000
            ? (this.forwardHeavy && this.budget >= 12000000 ? 8 : 4) : 2;
        this.mask = this.slots - 1;
        this.limit = Math.floor(this.slots * 0.75);
        this.keys = new Int32Array(this.slots * 2);
        this.depth = new oldDepth.constructor(this.slots);
        const keys = this.keys;
        for (let s = 0; s < oldDepth.length; s++) {
            const lo = oldKeys[2 * s];
            const hi = oldKeys[2 * s + 1];
            if (lo === 0 && hi === 0) continue;
            let slot = this.hash(lo, hi);
            while (keys[2 * slot] !== 0 || keys[2 * slot + 1] !== 0) slot = (slot + 1) & this.mask;
            keys[2 * slot] = lo;
            keys[2 * slot + 1] = hi;
            this.depth[slot] = oldDepth[s];
        }
    }
}

// Growable list of (lo, hi) pairs: one BFS level.
class PairList {
    constructor(capacity = 1024) {
        this.buf = new Int32Array(capacity * 2);
        this.n = 0;
    }

    push(lo, hi) {
        if (this.n * 2 + 2 > this.buf.length) {
            const bigger = new Int32Array(this.buf.length * 2);
            bigger.set(this.buf);
            this.buf = bigger;
        }
        this.buf[this.n * 2] = lo;
        this.buf[this.n * 2 + 1] = hi;
        this.n++;
    }
}

class Solver {
    constructor(bgGrid, fgGrid) {
        this.bgGrid = bgGrid;
        this.fgGrid = fgGrid;

        this.rowWalls = new Uint8Array(8);
        this.colWalls = new Uint8Array(8);
        this.rowTargets = new Uint8Array(8);
        this.rowBlocks = new Uint8Array(8);
        for (let r = 0; r < 8; r++) {
            for (let c = 0; c < 8; c++) {
                if (bgGrid[r][c] === '#') {
                    this.rowWalls[r] |= 1 << c;
                    this.colWalls[c] |= 1 << r;
                }
                if (bgGrid[r][c] === 'T') this.rowTargets[r] |= 1 << c;
                if (fgGrid[r][c] === 'Y') this.rowBlocks[r] |= 1 << c;
            }
        }

        this.startLo = packLo(this.rowBlocks);
        this.startHi = packHi(this.rowBlocks);
        this.goalLo = packLo(this.rowTargets);
        this.goalHi = packHi(this.rowTargets);
        this.blockCount = 0;
        this.targetCount = 0;
        for (let r = 0; r < 8; r++) {
            this.blockCount += popcountByte(this.rowBlocks[r]);
            this.targetCount += popcountByte(this.rowTargets[r]);
        }

        this.fwdL = [];
        this.fwdR = [];
        this.revRows = [null, null, [], []];
        this.revCols = [null, null, [], []];
        for (let r = 0; r < 8; r++) {
            this.fwdL.push(getForwardTable(2, this.rowWalls[r]));
            this.fwdR.push(getForwardTable(3, this.rowWalls[r]));
            this.revRows[2].push(getReverseTable(2, this.rowWalls[r]));
            this.revRows[3].push(getReverseTable(3, this.rowWalls[r]));
        }
        for (let c = 0; c < 8; c++) {
            this.revCols[2].push(getReverseTable(2, this.colWalls[c]));
            this.revCols[3].push(getReverseTable(3, this.colWalls[c]));
        }
        const columnTables = getColumnTables();
        this.colLo = columnTables.lo;
        this.colHi = columnTables.hi;

        // scratch space
        this.rows = new Uint8Array(8);
        this.cols = new Uint8Array(8);
        this.out = new Uint8Array(8);
        this.stuck = new Uint8Array(8);
        this.lists = new Array(8);
        this.lens = new Int32Array(8);
        this.idx = new Int32Array(8);
        this.predBuf = new Int32Array(1 << 12);
        this.nlo = 0;
        this.nhi = 0;

        this.wallLo = packLo(this.rowWalls);
        this.wallHi = packHi(this.rowWalls);
        this.initDistances();
    }

    // dist[cell] = fewest single steps from the cell to the nearest target (walls respected).
    initDistances() {
        this.dist = new Int32Array(64).fill(INF);
        const queue = [];
        for (let r = 0; r < 8; r++) {
            for (let c = 0; c < 8; c++) {
                if (this.rowTargets[r] & (1 << c)) {
                    this.dist[r * 8 + c] = 0;
                    queue.push(r * 8 + c);
                }
            }
        }
        for (let head = 0; head < queue.length; head++) {
            const cur = queue[head];
            const r = cur >> 3;
            const c = cur & 7;
            const next = this.dist[cur] + 1;
            const neighbours = [];
            if (r > 0) neighbours.push(cur - 8);
            if (r < 7) neighbours.push(cur + 8);
            if (c > 0) neighbours.push(cur - 1);
            if (c < 7) neighbours.push(cur + 1);
            for (const n of neighbours) {
                if (this.rowWalls[n >> 3] & (1 << (n & 7))) continue;
                if (this.dist[n] <= next) continue;
                this.dist[n] = next;
                queue.push(n);
            }
        }
    }

    fail(message) {
        return { success: false, message, path: [], states: [] };
    }

    // Returns an error message when the board can never be solved, otherwise null.
    validate() {
        for (let r = 0; r < 8; r++) {
            if (this.rowBlocks[r] & this.rowWalls[r]) return 'Invalid board: a block is placed inside a wall.';
        }

        if (this.blockCount !== this.targetCount) {
            const blockWord = this.blockCount === 1 ? 'block' : 'blocks';
            const targetWord = this.targetCount === 1 ? 'target' : 'targets';
            return `Unsolvable: target count must equal block count (${this.blockCount} ${blockWord}, ${this.targetCount} ${targetWord}).`;
        }

        // Blocks can never leave the connected region they start in, so every
        // region needs exactly as many targets as blocks.
        const seen = new Uint8Array(64);
        for (let s = 0; s < 64; s++) {
            if (seen[s] || (this.rowWalls[s >> 3] & (1 << (s & 7)))) continue;
            let blocks = 0;
            let targets = 0;
            const stack = [s];
            seen[s] = 1;
            while (stack.length > 0) {
                const cur = stack.pop();
                const r = cur >> 3;
                const c = cur & 7;
                if (this.rowBlocks[r] & (1 << c)) blocks++;
                if (this.rowTargets[r] & (1 << c)) targets++;
                const neighbours = [];
                if (r > 0) neighbours.push(cur - 8);
                if (r < 7) neighbours.push(cur + 8);
                if (c > 0) neighbours.push(cur - 1);
                if (c < 7) neighbours.push(cur + 1);
                for (const n of neighbours) {
                    if (seen[n] || (this.rowWalls[n >> 3] & (1 << (n & 7)))) continue;
                    seen[n] = 1;
                    stack.push(n);
                }
            }
            if (blocks !== targets) {
                return `Unsolvable: a region walled off from the rest has ${blocks} ${blocks === 1 ? 'block' : 'blocks'} but ${targets} ${targets === 1 ? 'target' : 'targets'}.`;
            }
        }
        return null;
    }

    unpack(lo, hi) {
        const rows = this.rows;
        rows[0] = lo & 255;
        rows[1] = (lo >>> 8) & 255;
        rows[2] = (lo >>> 16) & 255;
        rows[3] = lo >>> 24;
        rows[4] = hi & 255;
        rows[5] = (hi >>> 8) & 255;
        rows[6] = (hi >>> 16) & 255;
        rows[7] = hi >>> 24;
    }

    // Shift both 32-bit halves together. For vertical moves, propagate
    // blocked cells from the leading edge through each group of four rows.
    forwardMove(a, b, d) {
        if (d >= 2) {
            const t = d === 2 ? this.fwdL : this.fwdR;
            this.nlo = t[0][a&255] | t[1][a>>>8&255]<<8 | t[2][a>>>16&255]<<16 | t[3][a>>>24]<<24;
            this.nhi = t[4][b&255] | t[5][b>>>8&255]<<8 | t[6][b>>>16&255]<<16 | t[7][b>>>24]<<24;
        } else if (d === 0) {
            let l = a & ((this.wallLo << 8) | 255);
            l |= a & (l << 8);
            l |= a & (l << 8);
            l |= a & (l << 8);
            let h = b & ((this.wallHi << 8) | ((this.wallLo | l) >>> 24));
            h |= b & (h << 8);
            h |= b & (h << 8);
            h |= b & (h << 8);
            this.nlo = l | ((a ^ l) >>> 8) | ((b ^ h) << 24);
            this.nhi = h | ((b ^ h) >>> 8);
        } else {
            let h = b & ((this.wallHi >>> 8) | 0xff000000);
            h |= b & (h >>> 8);
            h |= b & (h >>> 8);
            h |= b & (h >>> 8);
            let l = a & ((this.wallLo >>> 8) | ((this.wallHi | h) << 24));
            l |= a & (l >>> 8);
            l |= a & (l >>> 8);
            l |= a & (l >>> 8);
            this.nhi = h | ((b ^ h) << 8) | ((a ^ l) >>> 24);
            this.nlo = l | ((a ^ l) << 8);
        }
    }

    // One move of every block. The result is left in this.nlo / this.nhi.
    move(lo, hi, dir) {
        this.unpack(lo, hi);
        const rows = this.rows;
        const out = this.out;

        if (dir === 2) {
            for (let r = 0; r < 8; r++) out[r] = this.fwdL[r][rows[r]];
        } else if (dir === 3) {
            for (let r = 0; r < 8; r++) out[r] = this.fwdR[r][rows[r]];
        } else {
            // Up/down: all 8 columns at once, one pass over the rows. A block is
            // stuck when the cell ahead is a wall or holds a stuck block.
            const stuck = this.stuck;
            const walls = this.rowWalls;
            if (dir === 0) {
                stuck[0] = rows[0];
                for (let r = 1; r < 8; r++) stuck[r] = rows[r] & (walls[r - 1] | stuck[r - 1]);
                for (let r = 0; r < 7; r++) out[r] = stuck[r] | (rows[r + 1] & ~stuck[r + 1]);
                out[7] = stuck[7];
            } else {
                stuck[7] = rows[7];
                for (let r = 6; r >= 0; r--) stuck[r] = rows[r] & (walls[r + 1] | stuck[r + 1]);
                for (let r = 1; r < 8; r++) out[r] = stuck[r] | (rows[r - 1] & ~stuck[r - 1]);
                out[0] = stuck[0];
            }
        }

        this.nlo = packLo(out);
        this.nhi = packHi(out);
    }

    // Fills this.predBuf with every state P where move(P, dir) equals the state in
    // this.rows / this.cols. Returns the count, or -1 when it would exceed `limit`.
    fillPredecessors(dir, limit) {
        const lists = this.lists;
        const lens = this.lens;
        const idx = this.idx;
        let total = 1;

        if (dir >= 2) {
            for (let r = 0; r < 8; r++) {
                const list = this.revRows[dir][r][this.rows[r]];
                if (list.length === 0) return 0;
                lists[r] = list;
                lens[r] = list.length;
                total *= list.length;
            }
        } else {
            const lineDir = dir === 0 ? 2 : 3;
            for (let c = 0; c < 8; c++) {
                const list = this.revCols[lineDir][c][this.cols[c]];
                if (list.length === 0) return 0;
                lists[c] = list;
                lens[c] = list.length;
                total *= list.length;
            }
        }

        if (total > limit) return -1;
        if (this.predBuf.length < total * 2) {
            let size = this.predBuf.length;
            while (size < total * 2) size *= 2;
            this.predBuf = new Int32Array(size);
        }
        const buf = this.predBuf;
        idx.fill(0);

        for (let k = 0; k < total; k++) {
            let lo;
            let hi;
            if (dir >= 2) {
                lo = lists[0][idx[0]] | (lists[1][idx[1]] << 8) | (lists[2][idx[2]] << 16) | (lists[3][idx[3]] << 24);
                hi = lists[4][idx[4]] | (lists[5][idx[5]] << 8) | (lists[6][idx[6]] << 16) | (lists[7][idx[7]] << 24);
            } else {
                lo = 0;
                hi = 0;
                for (let c = 0; c < 8; c++) {
                    const mask = lists[c][idx[c]];
                    lo |= this.colLo[c][mask];
                    hi |= this.colHi[c][mask];
                }
            }
            buf[2 * k] = lo | 0;
            buf[2 * k + 1] = hi | 0;

            let p = 7;
            while (p >= 0) {
                if (++idx[p] < lens[p]) break;
                idx[p] = 0;
                p--;
            }
        }
        return total;
    }

    prepareColumns() {
        for (let c = 0; c < 8; c++) {
            let m = 0;
            for (let r = 0; r < 8; r++) m |= ((this.rows[r] >> c) & 1) << r;
            this.cols[c] = m;
        }
    }

    toBigInt(lo, hi) {
        return (BigInt(hi >>> 0) << 32n) | BigInt(lo >>> 0);
    }

    // Replays `dirs` from the start, checks it ends on the goal, and builds the result object.
    makeResult(dirs, message) {
        let lo = this.startLo;
        let hi = this.startHi;
        const states = [this.toBigInt(lo, hi)];
        for (let i = 0; i < dirs.length; i++) {
            this.move(lo, hi, dirs[i]);
            lo = this.nlo;
            hi = this.nhi;
            states.push(this.toBigInt(lo, hi));
        }
        if (lo !== this.goalLo || hi !== this.goalHi) {
            return this.fail('Internal error: the reconstructed path does not reach the targets.');
        }
        return {
            success: true,
            message: message || `Solution in ${dirs.length} steps`,
            path: dirs.map((d) => DIR_CHARS[d]),
            states
        };
    }

    // Bit 0 transposes, bit 1 mirrors columns, bit 2 mirrors rows.
    // Only automorphisms fixing both endpoints can share a depth label.
    initSymmetries() {
        this.transforms = [];
        for (let t = 1; t < 8; t++) {
            let ok = true;
            for (const rows of [this.rowWalls, this.rowBlocks, this.rowTargets]) {
                for (let r = 0; r < 8 && ok; r++) for (let c = 0; c < 8; c++) {
                    const y = (t & 1 ? c : r) ^ (t & 4 ? 7 : 0);
                    const x = (t & 1 ? r : c) ^ (t & 2 ? 7 : 0);
                    if (((rows[r] >>> c) ^ (rows[y] >>> x)) & 1) { ok = false; break; }
                }
            }
            if (ok) this.transforms.push(t);
        }
        this.symmetric = this.transforms.length > 0;
        this.needsTranspose = this.transforms.some(t => t & 1);
        this.single = this.transforms.length === 1 ? this.transforms[0] : 0;
    }

    flipColumns(x) {
        x = ((x & 0x55555555) << 1) | ((x >>> 1) & 0x55555555);
        x = ((x & 0x33333333) << 2) | ((x >>> 2) & 0x33333333);
        return ((x & 0x0f0f0f0f) << 4) | ((x >>> 4) & 0x0f0f0f0f);
    }

    flipRows(x) {
        return (x << 24) | ((x & 0xff00) << 8) | ((x >>> 8) & 0xff00) | (x >>> 24);
    }

    canonical(a, b) {
        this.ca = a;
        this.cb = b;
        if (!this.symmetric) return;
        if (this.single === 1 || this.single === 2) {
            const h = this.single === 1 ? this.tb : this.flipColumns(b);
            if (h > b) return;
            const l = this.single === 1 ? this.ta : this.flipColumns(a);
            if (h < b || l < a) { this.ca = l; this.cb = h; }
            return;
        }
        for (let i = 0; i < this.transforms.length; i++) {
            const t = this.transforms[i];
            let l = t & 1 ? this.ta : a, h = t & 1 ? this.tb : b;
            if (t & 2) { l = this.flipColumns(l); h = this.flipColumns(h); }
            if (t & 4) { const tmp = l; l = this.flipRows(h); h = this.flipRows(tmp); }
            if (h < this.cb || (h === this.cb && l < this.ca)) {
                this.ca = l; this.cb = h;
            }
        }
    }

    initReverseFilter() {
        this.initSymmetries();
        // For each pair of lines, cache which directions have at least
        // one preimage on BOTH lines. Full segments may stay stationary.
        this.pairs = Array.from({length:4}, (_,d) => Array(4));
        const cache = new Map();
        for (let d = 0; d < 4; d++) for (let i = 0; i < 4; i++) {
            const walls = d < 2 ? this.colWalls : this.rowWalls;
            const key = ((d & 1) << 16) | walls[2*i] | walls[2*i+1] << 8;
            if (!cache.has(key)) cache.set(key, this.makePairs(d<2 ? this.revCols : this.revRows, d|2, i));
            this.pairs[d][i] = cache.get(key);
        }
        const build = tables => Array.from({length: 4}, (_, i) => {
            const flag = count => count === 1 ? 17 : count ? 1 : 0;
            const valid = r => Uint8Array.from({length: 256}, (_, x) =>
                flag(tables[2][r][x].length) | (flag(tables[3][r][x].length) << 1));
            const a = valid(i * 2), b = valid(i * 2 + 1);
            const pair = new Uint8Array(65536);
            for (let x = 0; x < pair.length; x++) pair[x] = a[x & 255] & b[x >>> 8];
            return pair;
        });
        this.horizontal = build(this.revRows);
        this.vertical = this.transforms.includes(1) ? this.horizontal : build(this.revCols);
    }

    transpose(a, b) {
        // Exchange 1-, 2-, then 4-bit groups across the diagonal.
        let t = (a ^ (a >>> 7)) & 0x00aa00aa;
        a ^= t ^ (t << 7);
        t = (b ^ (b >>> 7)) & 0x00aa00aa;
        b ^= t ^ (t << 7);
        t = (a ^ (a >>> 14)) & 0x0000cccc;
        a ^= t ^ (t << 14);
        t = (b ^ (b >>> 14)) & 0x0000cccc;
        b ^= t ^ (t << 14);
        this.ta = (a & 0x0f0f0f0f) | ((b & 0x0f0f0f0f) << 4);
        this.tb = ((a >>> 4) & 0x0f0f0f0f) | (b & 0xf0f0f0f0);
    }

    lookup(set, a, b) {
        if (!this.symmetric) return set.get(a, b);
        this.transpose(a, b);
        this.canonical(a, b);
        return set.get(this.ca, this.cb);
    }

    // Each 16-bit input pair occurs once across all output lists.
    // Store contiguous ranges, avoiding closures and sparse JS arrays.
    makePairs(tables, d, i) {
        const left = tables[d][2*i], right = tables[d][2*i+1];
        const offsets = new Uint32Array(65536);
        const values = new Uint16Array(65536);
        let n = 0;
        for (let key = 0; key < 65536; key++) {
            const start = n;
            const a = left[key & 255], b = right[key >>> 8];
            for (let j = 0; j < a.length; j++)
                for (let k = 0; k < b.length; k++) values[n++] = a[j] | b[k] << 8;
            // Low half: range start. High half: count. Empty ranges
            // can start at 65536 and wrap safely because count is zero.
            offsets[key] = (start & 65535) | ((n - start) << 16);
        }
        return { offsets, values };
    }

    // Bits 0..3: U, D, L, R have preimages. Bits 4..7: the preimage is unique.
    incoming(a, b, x, y) {
        const h = this.horizontal, v = this.vertical;
        const m = h[0][a & 65535] & h[1][a >>> 16] & h[2][b & 65535] & h[3][b >>> 16];
        const n = v[0][x & 65535] & v[1][x >>> 16] & v[2][y & 65535] & v[3][y >>> 16];
        return m << 2 | n;
    }

    // A shortest prefix cannot pass through its own successor. In each
    // wall-delimited line, moving d, opposite(d), d is equivalent to d.
    // Hence if P has only one parent, via opposite(d), that parent is
    // exactly move(P, d), the state we just expanded.
    viable(mask, d) {
        const reverse = 1 << (d ^ 1);
        return (mask & 15) && mask !== (reverse * 17);
    }

    // Look back a bounded number of moves, excluding self-loops and immediate
    // reversals. A shortest path never repeats a board. Reaching the
    // start is always sufficient. Look only for a witness and give
    // up conservatively if the local work limit is exceeded.
    probe(a, b, x, y, mask, d, lo, hi, depth = this.lookahead) {
        if (depth === this.lookahead) {
            this.workLeft = this.workLimit;
            // Probe-local graph traversal. Collisions cause a revisit only.
            // Compare both words before skipping any vertex.
            if (++this.stamp >= 0x7fffffff) { this.memo.fill(0); this.stamp = 1; }
            this.rootLo=lo;this.rootHi=hi;
        }
        const memo=this.memo;
        const hash=Math.imul(a ^ Math.imul(b,0x9e3779b9),0x85ebca6b)>>>23;
        if (memo[hash]===this.stamp && memo[hash+512]===a && memo[hash+1024]===b) return false;
        memo[hash]=this.stamp;memo[hash+512]=a;memo[hash+1024]=b;

        for (let k = 0; k < 4; k++) {
            if (!(mask & (1 << k)) || (k === (d ^ 1) && (mask & (16 << k)))) continue;
            const l = k < 2 ? x : a, h = k < 2 ? y : b;
            const p = this.pairs[k];
            const a0 = l & 65535, a1 = l >>> 16, a2 = h & 65535, a3 = h >>> 16;
            const t0 = p[0].offsets[a0], t1 = p[1].offsets[a1], t2 = p[2].offsets[a2], t3 = p[3].offsets[a3];
            const v0 = p[0].values, v1 = p[1].values, v2 = p[2].values, v3 = p[3].values;
            const end0 = (t0 & 65535) + (t0 >>> 16), end1 = (t1 & 65535) + (t1 >>> 16), end2 = (t2 & 65535) + (t2 >>> 16), end3 = (t3 & 65535) + (t3 >>> 16);
            for (let j0=t0 & 65535; j0<end0; j0++) for (let j1=t1 & 65535; j1<end1; j1++) {
                const u = v0[j0] | v1[j1] << 16;
                for (let j2=t2 & 65535; j2<end2; j2++) for (let j3=t3 & 65535; j3<end3; j3++) {
                    if (--this.workLeft < 0) return true;
                    const v = v2[j2] | v3[j3] << 16;
                    if (l === u && h === v) continue;
                    this.transpose(u, v);
                    const z = k < 2 ? this.ta : u, w = k < 2 ? this.tb : v;
                    if (z === lo && w === hi) continue;
                    if (z === this.startLo && w === this.startHi) return true;
                    if (z===this.rootLo && w===this.rootHi) continue;
                    const flags = k < 2 ? this.incoming(z, w, u, v) : this.incoming(u, v, this.ta, this.tb);
                    if (!this.viable(flags, k)) continue;
                    if (depth === 1 || this.probe(z, w, k < 2 ? u : this.ta, k < 2 ? v : this.tb, flags, k, a, b, depth - 1)) return true;
                }
            }
        }
        return false;
    }
    // In the tightest mode, favor backward expansion when fronts are close.
    // The first intersection is optimal: before expanding, the disjoint
    // balls exclude every path of length <= fDepth + bDepth.
    // Keep the synchronous API. A coordinator can also resolve layer
    // requests asynchronously without sharing the visited table.
    solve(maxNodes = 3000000, maxMillis = 9500) {
        const job = this.search(maxNodes, maxMillis, false);
        return job.next().value;
    }

    async solveParallel(maxNodes, maxMillis, createWorker, count = 4) {
        const pool = [];
        const timers = new Set();
        const size = Math.max(1, Math.min(9, count | 0));
        if (size < 2 || !createWorker) return this.solve(maxNodes, maxMillis);
        const job = this.search(maxNodes, maxMillis, true);
        let enabled = true;
        try {
            let step = job.next();
            while (!step.done) {
                const {front, deadline} = step.value;
                let blocks = null;
                if (enabled) {
                    try {
                        while (pool.length < size) pool.push(createWorker());
                        const tasks = pool.map((worker, i) => new Promise((resolve, reject) => {
                            // Stripe the layer to spread expensive neighboring states.
                            const data = new Int32Array(2 * Math.ceil((front.n - i) / size));
                            for (let r = i, j = 0; r < front.n; r += size) {
                                data[j++] = front.buf[2*r];
                                data[j++] = front.buf[2*r+1];
                            }
                            const timer = setTimeout(() => reject(Error('Worker timeout')), Math.min(2147483647, Math.max(1, deadline-Date.now())));
                            timers.add(timer);
                            worker.onmessage = e => {
                                clearTimeout(timer); timers.delete(timer);
                                if (!e.data || e.data.error || (e.data.result !== null &&
                                    (!(e.data.result instanceof Int32Array) || (e.data.result.length & 1))))
                                    reject(Error('Invalid worker response'));
                                else resolve(e.data.result);
                            };
                            worker.onerror = e => { clearTimeout(timer); timers.delete(timer); e.preventDefault?.(); reject(Error('Worker unavailable')); };
                            worker.postMessage({data, deadline, bg:this.bgGrid, fg:this.fgGrid, depth:this.lookahead, limit:this.workLimit}, [data.buffer]);
                        }));
                        blocks = await Promise.all(tasks);
                        this.parallelWorkers = size;
                    } catch (_) {
                        enabled = false;
                        for (const worker of pool.splice(0)) worker.terminate();
                    }
                }
                step = job.next(blocks);
            }
            return step.value;
        } finally {
            for (const timer of timers) clearTimeout(timer);
            for (const worker of pool) worker.terminate();
        }
    }

    static handleBatch(port) {
        let solver;
        port.onmessage = ({data: job}) => {
            try {
                if (!solver) {
                    solver = new Solver(job.bg,job.fg);
                    solver.initReverseFilter();
                    solver.initProbes(job.depth,job.limit);
                }
                const result = solver.expandReverse({buf:job.data,n:job.data.length/2},job.deadline);
                port.postMessage({result},result ? [result.buffer] : []);
            } catch (e) { port.postMessage({error:String(e)}); }
        };
    }

    initProbes(depth,limit) {
        this.lookahead=depth;
        this.workLimit=limit;
        this.memo=new Int32Array(3*512);
        this.stamp=0;
    }
    expandReverse(bFront,deadline) {
        const out=new PairList();
        let candidates=0;
        for (let i = 0; i < bFront.n; i++) {
            const lo = bFront.buf[2 * i];
            const hi = bFront.buf[2 * i + 1];
            this.transpose(lo, hi);
            const x = this.ta, y = this.tb;
            const mask = this.incoming(lo, hi, x, y);
            for (let d = 0; d < 4; d++) {
                if (!(mask & (1 << d))) continue;
                const l = d < 2 ? x : lo, h = d < 2 ? y : hi;
                const p = this.pairs[d];
                const a0 = l & 65535, a1 = l >>> 16, a2 = h & 65535, a3 = h >>> 16;
                const t0 = p[0].offsets[a0], t1 = p[1].offsets[a1], t2 = p[2].offsets[a2], t3 = p[3].offsets[a3];
                const v0 = p[0].values, v1 = p[1].values, v2 = p[2].values, v3 = p[3].values;
                const end0 = (t0 & 65535) + (t0 >>> 16), end1 = (t1 & 65535) + (t1 >>> 16), end2 = (t2 & 65535) + (t2 >>> 16), end3 = (t3 & 65535) + (t3 >>> 16);
                for (let j0=t0 & 65535; j0<end0; j0++) for (let j1=t1 & 65535; j1<end1; j1++) {
                    const u = v0[j0] | v1[j1] << 16;
                    for (let j2=t2 & 65535; j2<end2; j2++) for (let j3=t3 & 65535; j3<end3; j3++) {
                        if ((++candidates & 4095) === 0 && Date.now() > deadline) return null;
                        const v = v2[j2] | v3[j3] << 16;
                        if (u === l && v === h) continue;
                        this.transpose(u, v);
                        let plo = d < 2 ? this.ta : u, phi = d < 2 ? this.tb : v;
                        const tx = d < 2 ? u : this.ta, ty = d < 2 ? v : this.tb;
                        const flags = this.incoming(plo, phi, tx, ty);
                        if ((plo !== this.startLo || phi !== this.startHi) && !this.viable(flags, d)) continue;
                        this.ta = tx; this.tb = ty;
                        this.canonical(plo, phi);
                        const ca = this.ca, cb = this.cb;
                        if (ca === lo && cb === hi) continue;
                        if ((plo !== this.startLo || phi !== this.startHi) && !this.probe(plo, phi, tx, ty, flags, d, lo, hi)) continue;
                        out.push(ca,cb);
                    }
                }
            }
            if ((i & 255) === 255 && Date.now()>deadline) return null;
        }
        return out.buf.subarray(0,2*out.n);
    }

    expandForward(fFront, next, seen, nextDepth, deadline, maxStates, stop, forwardOnly) {
        for (let i = 0; i < fFront.n; i++) {
            const lo = fFront.buf[2 * i];
            const hi = fFront.buf[2 * i + 1];
            for (let d = 0; d < 4; d++) {
                this.forwardMove(lo, hi, d);
                if (this.needsTranspose) this.transpose(this.nlo, this.nhi);
                this.canonical(this.nlo, this.nhi);
                const nlo = this.ca, nhi = this.cb;
                if (nlo === lo && nhi === hi) continue;
                const full = seen.count >= maxStates;
                const tag = full ? seen.get(nlo, nhi) : seen.insert(nlo, nhi, nextDepth * 2);
                if (full && tag === -1) return stop('states');
                if (tag === -1) next.push(nlo, nhi);
                else if ((tag & 1) !== 0) {
                    const other = tag >>> 1;
                    const result = this.rebuildExactPath(seen, nlo, nhi, nextDepth, other);
                    result.searchStats = { states: seen.count, symmetries: this.transforms.length+1, forwardOnly, workers:this.parallelWorkers, lookahead: this.lookahead, forwardDepth: nextDepth, backwardDepth: other };
                    return { done: true, result };
                }
            }
            if ((i & 1023) === 1023) {
                if (Date.now() > deadline) return stop('time');
                if (seen.count > maxStates) return stop('states');
            }
        }
        return null;
    }

    *layers(deadline,maxStates,parallel) {
        this.initReverseFilter();
        this.parallelWorkers=1;
        const remaining = deadline - Date.now();
        const tight = maxStates < 3500000 && remaining >= 55000;
        const depth = tight ? 10 : parallel || (maxStates >= 20000000 && remaining >= 45000) || maxStates < 5500000 && remaining >= 55000 ? 8
                    : maxStates <= 12500000 && remaining >= 70000 ? 6 : 2;
        this.initProbes(depth, depth === 10 ? 384 : depth === 8 ? 240 : depth === 6 ? 160 : 64);
        const forwardWeight = depth >= 8 ? 2 : 1;
        // One shared visited table. Even labels come from the start,
        // odd labels from the goal. A collision reveals the other depth.
        const seen = new DepthSet();
        seen.budget = maxStates;
        seen.insert(this.startLo, this.startHi, 0);
        seen.insert(this.goalLo, this.goalHi, 1);

        let fFront = new PairList();
        let bFront = new PairList();
        fFront.push(this.startLo, this.startHi);
        bFront.push(this.goalLo, this.goalHi);
        let fDepth = 0;
        let bDepth = 0;
        let forwardOnly = false, forwardGrowth = 1, reverseGrowth = 1, reverseMillis = 0;

        const stop = (reason) => ({
            done: false,
            reason,
            stats: { forwardDepth: fDepth, backwardDepth: bDepth, states: seen.count }
        });

        while (fFront.n > 0 && bFront.n > 0) {
            if (Date.now() > deadline) return stop('time');
            if (seen.count > maxStates) return stop('states');

            // Estimate the cost of the next reverse layer using the last
            // completed layer. Only change scheduling, never discard states.
            const headroom = maxStates - seen.count;
            const estimate = bFront.n * Math.max(1, reverseGrowth);
            const costly = (forwardGrowth < 2.1 && bFront.n > 4 * fFront.n) ||
                estimate > headroom * 0.04 ||
                (reverseMillis * reverseGrowth > (deadline - Date.now()) * 0.35 &&
                 (reverseMillis > 1000 || deadline - Date.now() < 15000));
            if (fDepth >= 6 && fDepth >= bDepth + 3 && costly) {
                forwardOnly = seen.forwardHeavy = true;
            }
            if (forwardOnly || fFront.n * forwardWeight <= bFront.n) {
                const nextDepth = fDepth + 1;
                const next = new PairList();
                const hit = this.expandForward(fFront, next, seen, nextDepth, deadline, maxStates, stop, forwardOnly);
                if (hit) return hit;
                forwardGrowth = next.n / fFront.n;
                fFront = next;
                fDepth = nextDepth;
            } else {
                const started = Date.now();
                const nextDepth = bDepth + 1;
                const next = new PairList();
                let chunks = null;
                if (parallel && bFront.n >= 6000) chunks = yield {front:bFront,deadline};
                if (!chunks) chunks = [this.expandReverse(bFront,deadline)];
                for (const chunk of chunks) {
                    if (!chunk || Date.now()>deadline) return stop('time');
                    for (let i=0;i<chunk.length;i+=2) {
                        const plo=chunk[i],phi=chunk[i+1];
                        const full = seen.count >= maxStates;
                        const tag = full ? seen.get(plo, phi) : seen.insert(plo, phi, nextDepth * 2 + 1);
                        if (full && tag === -1) return stop('states');
                        if (tag === -1) next.push(plo, phi);
                        else if ((tag & 1) !== 1) {
                            const other = tag >>> 1;
                            const result = this.rebuildExactPath(seen, plo, phi, other, nextDepth);
                            result.searchStats = { states: seen.count, symmetries: this.transforms.length+1, forwardOnly, workers:this.parallelWorkers, lookahead: this.lookahead, forwardDepth: other, backwardDepth: nextDepth };
                            return { done: true, result };
                        }
                    }
                }
                reverseGrowth = next.n / bFront.n;
                reverseMillis = Date.now() - started;
                bFront = next;
                bDepth = nextDepth;
            }
        }

        return { done: true, result: this.fail('No solution exists for this board.') };
    }

    // Walks from the meeting state back to the start (using forward depths) and on to the goal
    // (using backward depths). No parent pointers are stored, so every step looks for a
    // neighbour whose depth label is exactly one smaller.
    rebuildExactPath(seen, lo, hi, forwardDepth, backwardDepth) {
        const prefix = [];
        let curLo = lo;
        let curHi = hi;
        for (let level = forwardDepth; level > 0; level--) {
            this.unpack(curLo, curHi);
            this.prepareColumns();
            let found = false;
            for (let d = 0; d < 4 && !found; d++) {
                const count = this.fillPredecessors(d, 50000000);
                if (count < 0) return this.fail('Internal error: too many predecessors while rebuilding the path.');
                const buf = this.predBuf;
                for (let k = 0; k < count; k++) {
                    if (this.lookup(seen, buf[2 * k], buf[2 * k + 1]) === 2 * (level - 1)) {
                        prefix.push(d);
                        curLo = buf[2 * k];
                        curHi = buf[2 * k + 1];
                        found = true;
                        break;
                    }
                }
            }
            if (!found) return this.fail('Internal error: could not rebuild the path from the start.');
        }
        prefix.reverse();

        const suffix = [];
        curLo = lo;
        curHi = hi;
        for (let level = backwardDepth; level > 0; level--) {
            let found = false;
            for (let d = 0; d < 4 && !found; d++) {
                this.move(curLo, curHi, d);
                if (this.lookup(seen, this.nlo, this.nhi) === 2 * level - 1) {
                    suffix.push(d);
                    curLo = this.nlo;
                    curHi = this.nhi;
                    found = true;
                }
            }
            if (!found) return this.fail('Internal error: could not rebuild the path to the goal.');
        }

        const dirs = prefix.concat(suffix);
        return this.makeResult(dirs, `Optimal solution in ${dirs.length} steps`);
    }

    // Guidance for the beam: smaller is better. Not a lower bound.
    beamScore(lo, hi) {
        this.unpack(lo, hi);
        let sum = 0;
        let max = 0;
        for (let r = 0; r < 8; r++) {
            const bits = this.rows[r];
            if (bits === 0) continue;
            for (let c = 0; c < 8; c++) {
                if ((bits & (1 << c)) === 0) continue;
                const d = this.dist[r * 8 + c];
                if (d >= INF) return INF;
                sum += d;
                if (d > max) max = d;
            }
        }
        return sum * 4 + max;
    }

    // Keeps the `width` best states per level. Only states that were actually kept
    // are remembered, so a pruned state may come back by another route later.
    // Match the whole target pattern even when displaced. Used only in
    // the fallback. A partial match never certifies a solution.
    translatedGoals() {
        const masks = [];
        for (let dr=-7;dr<=7;dr++) for (let dc=-7;dc<=7;dc++) {
            const rows = new Uint8Array(8);
            let count = 0;
            for (let r=0;r<8;r++) {
                if (r+dr<0 || r+dr>=8) continue;
                rows[r+dr] = dc<0 ? this.rowTargets[r]>>>-dc : this.rowTargets[r]<<dc;
                count += popcountByte(rows[r+dr]);
            }
            if (count===this.targetCount) masks.push(packLo(rows),packHi(rows));
        }
        return Int32Array.from(masks);
    }

    shapeScore(lo, hi, masks) {
        let best = 0;
        for (let i=0;i<masks.length;i+=2) {
            let a = lo & masks[i], b = hi & masks[i+1];
            a -= (a>>>1)&0x55555555;
            b -= (b>>>1)&0x55555555;
            a = (a&0x33333333) + ((a>>>2)&0x33333333);
            b = (b&0x33333333) + ((b>>>2)&0x33333333);
            const n = ((a+(a>>>4))&0x0f0f0f0f) + ((b+(b>>>4))&0x0f0f0f0f);
            best = Math.max(best,Math.imul(n,0x01010101)>>>24);
        }
        const tie = Math.imul(lo ^ Math.imul(hi,0x85ebca6b),0x9e3779b1)>>>25;
        return (this.targetCount-best)*128 + tie;
    }

    beamPass(width, deadline, maxStates, masks=null, maxDepth=BEAM_MAX_DEPTH) {
        const S = new StateStore(14);
        const root = S.add(this.startLo, this.startHi, -1, 0, 0);
        let beam = [root];

        const candCap = width * 4;
        const cLo = new Int32Array(candCap);
        const cHi = new Int32Array(candCap);
        const cParent = new Int32Array(candCap);
        const cDir = new Uint8Array(candCap);
        const cScore = new Int32Array(candCap);
        const order = new Int32Array(candCap);

        for (let depth = 0; depth < maxDepth; depth++) {
            let n = 0;
            for (let b = 0; b < beam.length; b++) {
                const node = beam[b];
                const lo = S.lo[node];
                const hi = S.hi[node];
                for (let j = 0; j < 4; j++) {
                    const d = BEAM_DIR_ORDER[j];
                    this.move(lo, hi, d);
                    const nlo = this.nlo;
                    const nhi = this.nhi;
                    if (nlo === lo && nhi === hi) continue;

                    if (nlo === this.goalLo && nhi === this.goalHi) {
                        const dirs = [d];
                        for (let k = node; S.parent[k] !== -1; k = S.parent[k]) dirs.push(S.dir[k]);
                        dirs.reverse();
                        return this.makeResult(dirs, `Alternate solution in ${dirs.length} steps (not proven optimal)`);
                    }

                    if (S.find(nlo, nhi) !== -1) continue;
                    const score = masks ? this.shapeScore(nlo,nhi,masks) : this.beamScore(nlo, nhi);
                    if (score >= INF) continue;
                    cLo[n] = nlo;
                    cHi[n] = nhi;
                    cParent[n] = node;
                    cDir[n] = d;
                    cScore[n] = score;
                    n++;
                }
                if ((b & 255) === 255 && Date.now() > deadline) return { success: false, reason: 'time' };
            }

            if (n === 0) return { success: false, reason: 'no candidates left' };
            if (Date.now() > deadline) return { success: false, reason: 'time' };

            for (let i = 0; i < n; i++) order[i] = i;
            const view = order.subarray(0, n);
            view.sort((a, b) => (cScore[a] - cScore[b]) || (cLo[a] - cLo[b]) || (cHi[a] - cHi[b]));

            const next = [];
            let prev = -1;
            for (let i = 0; i < n && next.length < width; i++) {
                const c = view[i];
                if (prev !== -1 && cLo[prev] === cLo[c] && cHi[prev] === cHi[c]) continue;
                prev = c;
                next.push(S.add(cLo[c], cHi[c], cParent[c], cDir[c], depth + 1));
            }
            beam = next;
            if (S.size > maxStates) return { success: false, reason: 'states' };
        }
        return { success: false, reason: 'depth limit' };
    }

    // Heuristic fallback: wider and wider beams until the time or state budget runs out.
    solveBeam(deadline, maxStates) {
        let reason = 'no candidates left';
        if (this.targetCount >= 6 && maxStates >= 200000 && deadline-Date.now()>500) {
            const masks = this.translatedGoals();
            if (masks.length >= 8) {
                const trial = this.beamPass(18000, Math.min(deadline,Date.now()+6000),
                    maxStates, masks, 56);
                if (trial.success) return trial;
            }
        }
        for (let i = 0; i < BEAM_WIDTHS.length; i++) {
            if (Date.now() > deadline) return { success: false, reason: 'time' };
            const result = this.beamPass(BEAM_WIDTHS[i], deadline, maxStates);
            if (result.success) return result;
            reason = result.reason;
            if (reason === 'time' || reason === 'states') break;
        }
        return { success: false, reason };
    }

    *search(maxNodes, maxMillis, parallel) {
        const t0 = Date.now();
        const hasLimit = maxMillis > 0;
        const finalDeadline = hasLimit ? t0 + maxMillis : Infinity;
        // Reserve 20% for fallback on short runs, but at most eight seconds.
        const exactDeadline = hasLimit ? t0 + Math.max(maxMillis * EXACT_TIME_SHARE, maxMillis - 8000) : Infinity;

        const problem = this.validate();
        if (problem) return this.fail(problem);

        if (this.startLo === this.goalLo && this.startHi === this.goalHi) {
            return this.makeResult([], 'Optimal solution in 0 steps');
        }

        const exact = yield* this.layers(exactDeadline,maxNodes,parallel);
        if (exact.done) {
            exact.result.message += ' · V9.1';
            return exact.result;
        }

        const beam = this.solveBeam(finalDeadline, maxNodes);
        if (beam.success) {
            const stats = exact.stats;
            beam.message += ' · V9.1 · Exact stopped (' + exact.reason + ')' +
                (stats ? ' · ' + stats.states.toLocaleString('en-US') + ' states · ' +
                stats.forwardDepth + ' + ' + stats.backwardDepth : '');
            return beam;
        }

        const describe = (reason) => (reason === 'time' ? 'time limit reached'
            : reason === 'states' ? 'state budget reached' : reason);
        const progress = exact.stats
            ? ` after ${exact.stats.states.toLocaleString('en-US')} states (searched ${exact.stats.forwardDepth} steps from the start and ${exact.stats.backwardDepth} back from the targets)`
            : '';
        return this.fail(
            `No solution found. V9.1 · This does not mean the puzzle is unsolvable. Exact search stopped (${describe(exact.reason)})${progress}; ` +
            `beam search stopped (${describe(beam.reason)}). ` +
            'Try a longer time limit or a larger state budget.'
        );
    }
}








// Mark the loaded script separately from the version returned by the worker.
if (typeof document !== 'undefined' && document.getElementById) {
    const heading = document.querySelector?.('#status-panel h3');
    if (heading) heading.textContent = 'Solver Status · V9.1';
}



