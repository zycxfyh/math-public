// Reuse the very same diagram and engine as the reader.
const params = new URLSearchParams();
globalThis.UI = {
  params, $: s => document.querySelector(s),
  t: (en,zh) => document.documentElement.lang.startsWith("zh") ? zh : en,
  int: (_key, fallback) => fallback
};
