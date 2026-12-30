(() => {
  'use strict';
  const { t, $, all, params, int, norm, update, reset } = UI;
  if ($('#hero-graph')) {
    const examples = [[21,'±1, ±6'], [21,'±1, ±8'], [38,'±1, ±7, ±11'], [38,'±1, ±8, ±12']];
    let number = int('graph', 0, 0, 3);
    function showGraph(i) {
      number = (i + examples.length) % examples.length;
      const [n, jumps] = examples[number];
      const graph = $('#hero-graph');
      graph.src = 'graph-' + number + '.svg';
      graph.alt = t('Cayley graph on ' + n + ' vertices, ', n + ' 个顶点的 Cayley 图，') + jumps;
      $('#graph-label strong').textContent = 'ℤ / ' + n + 'ℤ';
      $('#graph-label span').textContent = jumps;
      $('#step').textContent = (number + 1) + ' / 4';
      for (const a of all('.hero-figure a')) a.href = a.getAttribute('href').split('?')[0] + '?graph=' + number;
    }
    for (const [id, delta] of [['prev', -1], ['next', 1]]) {
      $('#' + id).onclick = () => {
        showGraph(number + delta);
        update({ graph: number || '' });
      };
    }
    showGraph(number);
  }
  if (!$('#index')) {
    document.documentElement.classList.add('interactive');
    return;
  }
  const inputs = { q: $('#search'), subject: $('#subject'), methods: $('#methods'), contributions: $('#contributions') };
  reset(inputs);
  const tabs = all('.tabs button');
  let kind = tabs.find(b => b.dataset.kind === params.get('kind'))?.dataset.kind || '';
  const records = JSON.parse($('#index').textContent);
  for (const r of records) {
    r.el = document.getElementById(r.id);
    r.text = norm(r.text);
    r.decls = r.decls.map(([name, file, id]) => ({ name, id, text: norm(name + ' ' + file) }));
  }
  function refresh(save = true) {
    const values = Object.fromEntries(Object.entries(inputs).map(([k, input]) => [k, input.value]));
    const terms = norm(values.q).split(' ').filter(Boolean);
    let count = 0;
    for (const b of tabs) b.setAttribute('aria-pressed', String(b.dataset.kind === kind));
    for (const r of records) {
      const hits = r.el.querySelector('.hits');
      hits.hidden = true;
      hits.replaceChildren();
      r.el.hidden = true;
      if ((kind && kind !== r.kind && !(kind === 'lab' && r.lab) && !(kind === 'new' && r.new)) ||
          (values.subject && r.subject !== values.subject) ||
          (values.methods && !r.methods.includes(values.methods)) ||
          (values.contributions && !r.contributions.includes(values.contributions))) continue;
      const familyHit = terms.every(term => r.text.includes(term));
      const matches = terms.length && (!familyHit || terms.join('').length >= 5)
        ? r.decls.filter(d => terms.every(term => d.text.includes(term))) : [];
      if (!familyHit && !matches.length) continue;
      if (matches.length) {
        const item = r.el.querySelector('h4 a').getAttribute('href');
        for (const d of matches.slice(0, 3)) {
          const a = document.createElement('a');
          a.href = item + '#' + d.id;
          a.textContent = d.name;
          hits.append(a);
        }
        if (matches.length > 3) {
          const a = document.createElement('a');
          a.textContent = t('All ' + matches.length + ' matching declarations', '全部 ' + matches.length + ' 条匹配声明');
          a.href = item + '?q=' + encodeURIComponent(values.q) + '#lean';
          hits.append(a);
        }
        hits.hidden = false;
      }
      r.el.hidden = false;
      count++;
    }
    for (const section of all('.subject')) {
      const size = section.querySelectorAll('article:not([hidden])').length;
      section.hidden = !size;
      section.querySelector('small').textContent = size;
    }
    $('#count').textContent = t(count + (count === 1 ? ' family' : ' families'), count + ' 个研究专题');
    $('#empty').hidden = count > 0;
    $('#reset-all').hidden = !kind && !Object.values(values).some(Boolean);
    if (save) update({ ...values, kind }, '');
  }
  for (const input of Object.values(inputs)) input.addEventListener('input', () => refresh());
  for (const button of tabs) button.onclick = () => { kind = button.dataset.kind; refresh(); };
  $('#clear').onclick = $('#reset-all').onclick = () => {
    kind = '';
    for (const input of Object.values(inputs)) input.value = '';
    refresh();
    inputs.q.focus();
  };
  refresh(false);
  document.documentElement.classList.add('interactive');
})();
