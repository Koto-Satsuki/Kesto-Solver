// BGM via the official YouTube embed. The player only loads after a click,
// because browsers block autoplay with sound.
(() => {
    'use strict';

    const VIDEO_ID = 'oAuHI0tzCEk';
    const button = document.getElementById('btn-bgm');
    const holder = document.getElementById('bgm-player');

    button.addEventListener('click', () => {
        if (holder.firstChild) {
            holder.textContent = '';          // removing the iframe stops the music
            button.textContent = '♪ Play BGM';
            return;
        }
        const frame = document.createElement('iframe');
        frame.src = `https://www.youtube.com/embed/${VIDEO_ID}?autoplay=1&loop=1&playlist=${VIDEO_ID}&playsinline=1`;
        frame.title = 'Background music';
        frame.allow = 'autoplay; encrypted-media';
        frame.referrerPolicy = 'strict-origin-when-cross-origin';
        holder.appendChild(frame);
        button.textContent = '■ Stop BGM';
    });
})();
