// BGM from a local audio file (bgm.mp3, next to index.html). No visible player.
(() => {
    'use strict';

    const button = document.getElementById('btn-bgm');
    const audio = new Audio('bgm.mp3');
    audio.loop = true;
    audio.volume = 0.4;           // 0 (silent) to 1 (full)
    audio.preload = 'none';       // download only after the first click

    audio.addEventListener('play', () => { button.textContent = '■ Stop BGM'; });
    audio.addEventListener('pause', () => { button.textContent = '♪ Play BGM'; });

    button.addEventListener('click', () => {
        if (!audio.paused) {
            audio.pause();
            return;
        }
        audio.play().catch((err) => {
            console.warn('Could not play bgm.mp3', err);
            button.textContent = 'BGM unavailable';
        });
    });
})();
