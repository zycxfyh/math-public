(() => {
  'use strict';
  const zh = document.documentElement.lang.startsWith('zh');
  const t = (en, cn) => zh ? cn : en;
  const $ = selector => document.querySelector(selector);
  const all = selector => [...document.querySelectorAll(selector)];
  const state = new URL(location.href);
  const params = state.searchParams;
  const norm = value => value.toLowerCase().normalize('NFKD')
    .replace(/\p{M}/gu, '').replace(/[^\p{L}\p{N}]+/gu, ' ').trim();
  const int = (key, fallback, min, max) => {
    if (!/^\d+$/.test(params.get(key))) return fallback;
    const n = Number(params.get(key));
    return n >= min && n <= max ? n : fallback;
  };
  function localeLink() {
    const link = $('a.lang');
    if (link) link.href = link.getAttribute('href').split(/[?#]/)[0] + state.search + state.hash;
  }
  // Retain working parameters across language switches even on restrictive file: origins.
  function update(values, hash = state.hash) {
    for (const [key, value] of Object.entries(values)) {
      if (value === '' || value === null) params.delete(key);
      else params.set(key, value);
    }
    state.hash = hash;
    try { history.replaceState(null, '', state); }
    catch { /* Some browsers restrict URL changes on file: pages. */ }
    localeLink();
  }
  const share = () => state.protocol === 'file:'
    ? state.pathname.split('/').pop() + state.search + state.hash : state.href;
  function download(data, name) {
    const json = JSON.stringify(data, (_, value) => typeof value === 'bigint' ? String(value) : value, 2);
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([json + '\n'], { type: 'application/json' }));
    a.download = name;
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 2000);
  }
  function reset(inputs) {
    for (const [key, input] of Object.entries(inputs)) {
      const value = params.get(key);
      if (value !== null) input.value = value;
      if (input.selectedIndex === -1) input.selectedIndex = 0;
    }
    document.addEventListener('keydown', event => {
      if (event.key === '/' && !event.ctrlKey && !event.metaKey && !event.altKey &&
          !event.target.matches('input,select,textarea,[contenteditable]')) {
        event.preventDefault();
        inputs.q.focus();
      }
    });
  }
  function reveal() {
    const target = document.getElementById(location.hash.slice(1));
    if (target?.matches('details')) {
      target.open = true;
      target.scrollIntoView({ block: 'start' });
    }
    localeLink();
  }
  document.addEventListener('click', async event => {
    if (event.target.closest('[data-print]')) window.print();
    const button = event.target.closest('.copy');
    if (!button) return;
    const text = button.dataset.name || document.getElementById(button.dataset.copy).textContent;
    try {
      await navigator.clipboard.writeText(text);
      const original = [...button.childNodes];
      button.textContent = t('Copied', '已复制');
      button.disabled = true;
      setTimeout(() => { button.replaceChildren(...original); button.disabled = false; }, 1500);
    } catch {
      window.prompt(t('Copy the text below', '请复制下方内容'), text);
    }
  });
  window.addEventListener('hashchange', () => { state.hash = location.hash; reveal(); });
  document.addEventListener('DOMContentLoaded', reveal);
  globalThis.UI = { t, zh, $, all, params, int, norm, update, share, download, reset,
    get hash() { return state.hash; } };
  localeLink();
})();
