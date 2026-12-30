// Local-only source browser. Treat Lean text as data, never as HTML.
(() => {
  'use strict';
  const { t, zh, $, norm, params, reset, update } = UI;
  const end = zh ? '.zh.html' : '.html', manifest = globalThis.LeanIndex;
  const { modules } = manifest;
  const revision = document.body.dataset.ref;
  const defaultFile = 'lean/p064-exact-cover4/OriginalCover4.lean';
  const requested = params.get('file') || defaultFile;
  const id = modules.findIndex(m => m.path === requested), current = modules[id];
  const set = (selector, text) => { $(selector).textContent = text; };
  const el = (tag, text, className) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (className) node.className = className;
    return node;
  };
  const link = (label, href, cls) => {
    const node = el('a', label, cls);
    node.href = href;
    return node;
  };
  const fileLink = (m, n = 1) => 'reader' + end + '?file=' + encodeURI(m.path) + '#L' + n;
  const item = child => {
    const li = el('li');
    li.append(child);
    return li;
  };
  function fail(message) {
    $('#reader-error').hidden = false;
    set('#reader-error', message);
    $('.reader').hidden = true;
  }
  if (!current || manifest.revision !== revision) {
    fail(t('This source is absent from the current snapshot. Open the reader from the navigation to reset.',
      '当前快照没有这份源码。请从顶部导航重新进入 Lean 阅读器。'));
    return;
  }
  const graph = ImportPaths.index(modules);
  const family = 'r/' + current.family + end;
  const github = 'https://github.com/zycxfyh/math-public/blob/' + revision + '/' + current.path;
  $('#reader-back').href = $('#family-link').href = family;
  $('#reader-back').lastChild.textContent = t('Research notes', '研究说明');
  $('#origin').href = github;
  set('#filename', current.path.split('/').pop());
  set('#project-name', current.group + ' · Lean ' + current.lean);
  set('#pinned-path', revision.slice(0, 10) + ' / ' + current.path);
  document.title = $('#filename').textContent + ' · Proof Atlas';

  function section(name, children) {
    const list = $('#' + name);
    list.parentElement.hidden = !children.length;
    set('#n-' + name, children.length);
    list.replaceChildren(...children.map(item));
  }
  const moduleLink = m => link(m.module, fileLink(m));
  section('deps', current.imports.map(i => moduleLink(modules[i])));
  section('users', graph.incoming[id].map(i => moduleLink(modules[i])));
  section('external', current.external.map(name => el('code', name)));
  section('names', current.declarations.map(([line, name, anchor]) => {
    const box = el('div'), label = link(name, '#L' + line);
    const record = link(t('Record ↗', '声明记录 ↗'), family + '#' + anchor, 'record');
    record.setAttribute('aria-label', t('Record for ', '声明记录 ') + name);
    box.append(label, el('small', 'L' + line), record);
    return box;
  }));

  const inputs = { q: $('#search'), group: $('#project') };
  reset(inputs);
  let hits = [];
  function show(limit) {
    const list = $('#found');
    list.replaceChildren();
    for (const [m, decl] of hits.slice(0, limit)) {
      const a = decl ? link(decl[1], fileLink(m,decl[0])) : moduleLink(m);
      if (m === current) a.setAttribute('aria-current', 'page');
      const li = item(a);
      li.append(el('small', m.group + (decl ? ' · L' + decl[0] : '')));
      list.append(li);
    }
    $('#more').hidden = hits.length <= limit;
    $('#more').onclick = () => show(limit + 60);
  }
  function search(save) {
    const {q, group} = inputs;
    const enabled = !!(q.value.trim() || group.value);
    $('#matches').hidden = !enabled;
    $('#outline').hidden = enabled;
    if (save) update({q:q.value, group:group.value});
    if (!enabled) return;
    const terms = norm(q.value).split(' ').filter(Boolean);
    const matches = text => terms.every(term => text.includes(term));
    hits = [];
    for (const m of modules) {
      if (group.value && m.group !== group.value) continue;
      if (matches(m.text ??= norm(m.path + ' ' + m.module))) hits.push([m,null]);
      else for (const d of m.declarations) if (matches(norm(d[1]))) hits.push([m,d]);
    }
    set('#results-count', t('Matches · ', '匹配 · ') + hits.length.toLocaleString('en-US'));
    show(60);
  }
  for (const input of Object.values(inputs)) input.oninput = () => search(true);
  $('#reset-search').onclick = () => {
    inputs.q.value = inputs.group.value = '';
    search(true);
    inputs.q.focus();
  };
  search(false);

  const keywords = new Set(('theorem lemma example def instance where by import public private protected ' +
    'section end namespace open noncomputable module variable variables structure abbrev inductive ' +
    'axiom class extends deriving match if then else with do let in have show from exact fun forall ' +
    'return simp rw apply intro obtain refine cases constructor rfl decide native_decide').split(' '));
  // A small display lexer. It does not elaborate terms. Keep strings and nested comments intact.
  function sourceLines(raw) {
    const lines = raw.replace(/^\uFEFF/, '').replace(/\r\n/g, '\n').replace(/\n$/, '').split('\n');
    const fragment = document.createDocumentFragment();
    const parts = /--|\/-|-\/|\\.|"|[\p{L}_][\p{L}\p{M}\p{N}_'!?]*|\d+|:=|=>|→|←|∀|∃/gu;
    let depth = 0, string = false;
    lines.forEach((text, i) => {
      const row = el('span', undefined, 'code-line');
      row.id = 'L' + (i + 1);
      const number = link(i + 1, '#' + row.id, 'line-no');
      number.tabIndex = -1;
      number.setAttribute('aria-label', t('Line ', '行 ') + (i + 1));
      const code = el('code');
      row.append(number, code);
      let start = 0;
      function paint(end, type) {
        if (end <= start) return;
        const piece = text.slice(start, end);
        code.append(type ? el('span', piece, type) : document.createTextNode(piece));
        start = end;
      }
      // Avoid building thousands of nodes for a generated, single-line data table.
      if (text.length <= 3000 || string || depth) {
        for (const token of text.matchAll(parts)) {
          const part = token[0], a = token.index, b = a + part.length;
          if (depth) {
            if (part === '/-') depth++;
            if (part === '-/' && !--depth) paint(b, 'com');
          } else if (string) {
            if (part === '"') { string = false; paint(b, 'lit'); }
          } else if (part === '--') {
            paint(a); paint(text.length,'com'); break;
          } else if (part === '/-') {
            paint(a); depth++;
          } else if (part === '"') {
            paint(a); string = true;
          } else if (keywords.has(part) || /^[→←∀∃:=]/u.test(part)) {
            paint(a); paint(b, 'kw');
          } else if (/^\d/.test(part)) {
            paint(a); paint(b, 'lit');
          }
        }
      }
      paint(text.length, depth ? 'com' : string ? 'lit' : '');
      fragment.append(row);
    });
    if (lines.length !== current.lines) throw new Error('Line count mismatch');
    $('#source').replaceChildren(fragment);
    $('#lineno').max = lines.length;
    set('#line-count', t('of ' + lines.length, '共 ' + lines.length + ' 行'));
  }
  const scroll = $('.source-scroll');
  function focusLine() {
    const requestedLine = /^#L(\d+)$/.exec(UI.hash);
    const n = requestedLine ? Number(requestedLine[1]) : current.declarations[0]?.[0] ?? 1;
    const target = document.getElementById('L' + n) || document.getElementById('L1');
    if (!target) return;
    const number = target.id.slice(1);
    $('#source .selected')?.classList.remove('selected');
    target.classList.add('selected');
    $('#lineno').value = number;
    $('#origin').href = github + '#' + target.id;
    scroll.scrollTop = Math.max(0, target.offsetTop - 80);
    scroll.scrollLeft = 0;
  }
  $('#go').onsubmit = e => {
    e.preventDefault();
    const anchor = '#L' + Number($('#lineno').value);
    update({}, anchor);
    focusLine();
    scroll.focus({preventScroll:true});
  };
  window.addEventListener('hashchange', focusLine);
  const wrap = $('#wrap-lines');
  wrap.checked = matchMedia('(max-width: 760px)').matches;
  const reflow = () => {
    $('#source').classList.toggle('wrapped', wrap.checked);
    focusLine();
  };
  wrap.onchange = reflow;
  const loadingError = () => fail(t('Could not verify this source file. Reopen a complete copy of the same build.',
    '无法读取或核对源码。请确认文件来自同一份完整构建。'));
  async function load() {
    const raw = globalThis.LeanText[id];
    if (typeof raw !== 'string') throw new Error('Missing source text');
    if (globalThis.crypto?.subtle) {
      const hash = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(raw));
      const encoded = Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2,'0')).join('');
      if (encoded !== current.sha256) throw new Error('Source digest mismatch');
      set('#hash-status', t('SHA-256 matched', 'SHA-256 吻合'));
    } else set('#hash-status', t('Digest unavailable', '无法核对摘要'));
    $('#hash-status').title = current.sha256;
    set('#raw-code', raw);
    sourceLines(raw);
    mountImportPaths(graph, id, revision, { el, link, fileLink, set });
    document.documentElement.classList.add('interactive');
    reflow();
  }
  const asset = document.createElement('script');
  asset.src = 'source/' + current.chunk + '.js';
  asset.onload = () => load().catch(loadingError);
  asset.onerror = loadingError;
  document.head.append(asset);
})();
