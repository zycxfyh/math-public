// Reader controls are separate from the graph algorithm so the graph can be audited without a browser.
globalThis.mountImportPaths = function (graph, id, revision, helpers) {
  'use strict';
  const { $, t, norm, params, update, share, download } = UI;
  const { el, link, fileLink, set } = helpers;
  const { modules } = graph, root = modules[id];
  const panel = $('#paths'), options = $('#path-choices'), depth = $('#path-depth');
  const query = $('#path-search'), rank = $('#path-rank'), box = $('#path-display');
  const tabs = [$('#path-deps'), $('#path-users')];
  const searches = [false, true].map(r => ImportPaths.explore(graph, id, r));
  const [out, back] = searches.map(s => s.targets.length);
  const num = value => value.toLocaleString('en-US');
  const steps = n => t(n + (n === 1 ? ' step' : ' steps'), n + ' 步');
  if (!(out || back)) return;
  panel.hidden = false;
  set('#path-root', root.module);
  set('#path-summary', t('Direct and indirect · ' + num(out) + ' imported · ' + num(back) + ' importing this file',
    '直接与间接 · 引用 ' + num(out) + ' 个文件 · 被 ' + num(back) + ' 个文件引用'));
  let search, active, number, record, matches;
  function save() {
    const open = panel.open && record;
    update({ to: open ? modules[active].path : null, route: open && number !== 1n ? String(number) : null });
  }
  function error(message) {
    box.hidden = true;
    record = null;
    set('#path-error', message);
    $('#path-error').hidden = false;
    save();
  }
  function display(index, nth = 1n) {
    active = index;
    number = nth;
    const total = search.count.get(index);
    record = ImportPaths.describe(graph, search, index, number, revision);
    box.hidden = false;
    $('#path-error').hidden = true;
    const parts = t(total === 1n ? 'one shortest path' : num(total) + ' shortest paths',
      num(total) + ' 条最短路径');
    set('#path-result', steps(record.distance) + ' · ' + parts);
    const path = $('#path-steps');
    path.replaceChildren();
    for (const item of record.route) {
      const li = el('li');
      const line = item.import_line;
      const name = link(item.module, fileLink({ path: item.file }, line || 1));
      name.title = item.file;
      li.append(name);
      if (line) {
        const source = link('L' + line, name.href, 'import-line');
        source.setAttribute('aria-label', item.module + ' L' + line + ' · import ' + item.imports);
        li.append(source);
      }
      path.append(li);
    }
    path.scrollTop = 0;
    $('#path-number').hidden = total === 1n;
    $('#path-prev').disabled = number === 1n;
    $('#path-next').disabled = number === total;
    set('#path-total', '/ ' + num(total));
    rank.value = String(number);
    rank.setCustomValidity('');
    rank.size = Math.max(2, String(total).length);
    for (const b of options.querySelectorAll('button'))
      b.setAttribute('aria-pressed', String(Number(b.value) === index));
    save();
  }
  function choices(limit, start = 0) {
    const list = document.createDocumentFragment();
    for (const i of matches.slice(start, limit)) {
      const b = el('button');
      b.value = i;
      b.title = modules[i].path;
      b.setAttribute('aria-pressed', String(i === active));
      b.append(el('span', modules[i].module), el('small', steps(search.depth.get(i))));
      b.onclick = () => display(i);
      const li = el('li');
      li.append(b);
      list.append(li);
    }
    options.append(list);
    const more = $('#path-more');
    more.hidden = matches.length <= limit;
    more.onclick = () => {
      choices(limit + 60, limit);
      options.children[limit].firstChild.focus({preventScroll: true});
      options.scrollTop = options.children[limit].offsetTop;
    };
  }
  function filter(preferred, nth = 1n) {
    const terms = norm(query.value).split(' ').filter(Boolean);
    matches = search.targets.filter(i => {
      if (depth.value && search.depth.get(i) !== Number(depth.value)) return false;
      if (!terms.length) return true;
      const m = modules[i];
      const text = m.pathText ??= norm(m.path + ' ' + m.module + ' ' + m.declarations.map(d => d[1]).join(' '));
      return terms.every(w => text.includes(w));
    });
    set('#path-count', t('Matching files · ', '匹配文件 · ') + num(matches.length));
    options.replaceChildren();
    $('#path-more').hidden = true;
    if (!matches.length) {
      error(t('No matching file. Try another name or distance.', '没有匹配的文件，请更换名称或步数。'));
      return;
    }
    active = matches.includes(preferred) ? preferred : matches[0];
    // Pin an explicitly requested or suggested file to the top, even on a large graph.
    matches.splice(matches.indexOf(active),1);
    matches.unshift(active);
    choices(60);
    options.scrollTop = 0;
    display(active,nth);
  }
  function select(side, goal, rawRank) {
    search = searches[side];
    tabs.forEach((tab, i) => tab.setAttribute('aria-pressed', String(i === side)));
    query.value = '';
    const makeOption = (text, value) => Object.assign(el('option',text), { value });
    depth.replaceChildren(makeOption(t('All distances','所有步数'),''),
      ...search.levels.map((n,d) => makeOption(steps(d+1) + ' · ' + num(n), d+1)));
    if (goal === undefined) {
      // Prefer an example with alternative shortest paths. Ties favor a nearer file.
      goal = search.targets.reduce((a,b) => search.count.get(b) > search.count.get(a) ? b : a);
    }
    const total = search.count.get(goal);
    const valid = rawRank === null || rawRank === undefined ||
      (rawRank.length <= String(total).length && /^[1-9]\d*$/.test(rawRank) && BigInt(rawRank) <= total);
    filter(goal, valid && rawRank ? BigInt(rawRank) : 1n);
    if (!valid) error(t('Unknown path number. Choose a file to start over.', '路径序号无效，请重新选择文件。'));
  }
  tabs.forEach((tab, i) => {
    tab.querySelector('span').textContent = num(searches[i].targets.length);
    tab.disabled = !searches[i].targets.length;
    tab.onclick = () => select(i);
  });
  query.oninput = depth.onchange = () => filter();
  $('#path-prev').onclick = () => display(active, number-1n);
  $('#path-next').onclick = () => display(active, number+1n);
  rank.oninput = () => rank.setCustomValidity('');
  $('#path-number').onsubmit = event => {
    event.preventDefault();
    const total = search.count.get(active);
    if (rank.value.length > String(total).length || !/^[1-9]\d*$/.test(rank.value) || BigInt(rank.value) > total) {
      rank.setCustomValidity(t('Enter a number from 1 to ', '请输入 1 到 ') + num(total) + t('', ' 之间的序号'));
      rank.reportValidity();
      return;
    }
    display(active,BigInt(rank.value));
  };
  $('#path-save').onclick = () => download(record, 'lean-import-path.json');
  const copy = $('#path-copy');
  if (location.protocol === 'file:') copy.lastChild.textContent = t('Copy parameters', '复制参数');
  copy.onclick = () => { copy.dataset.name = share(); };
  const requested = params.get('to');
  const initial = out ? 0 : 1;
  // A search input event can precede the asynchronous details toggle. Initialize the
  // selected direction synchronously, before any event can read the reachable files.
  panel.ontoggle = save;
  if (requested) {
    panel.open = true;
    const i = modules.findIndex(m => m.path === requested);
    const side = searches.findIndex(s => i !== id && s.depth.has(i));
    if (side < 0) {
      select(initial);
      error(t('No import path to that file. Pick a reachable file.', '该文件与当前模块没有引用路径。请从列表重新选择。'));
    } else select(side, i, params.get('route'));
  } else select(initial);
};
