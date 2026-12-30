(() => {
  'use strict';
  const { t, $, all, norm, update, reset } = UI;
  const inputs = { q: $('#search'), axioms: $('#axioms') };
  if ($('#group')) inputs.group = $('#group');
  if ($('#period')) inputs.period = $('#period');
  reset(inputs);
  const records = all('.decl').map(el => {
    const source = 'lean/' + decodeURIComponent(el.querySelector('.links a').getAttribute('href').split('/lean/').pop().split('#')[0]);
    return { el, text: norm(el.querySelector('summary code').textContent + ' ' + source) };
  });
  function refresh(save = true) {
    const terms = norm(inputs.q.value).split(' ').filter(Boolean);
    let count = 0;
    for (const { el, text } of records) {
      el.hidden = (inputs.axioms.value !== '' && inputs.axioms.value !== el.dataset.n)
        || (inputs.group?.value && inputs.group.value !== el.dataset.group)
        || (inputs.period?.value && inputs.period.value !== el.dataset.delta)
        || !terms.every(term => text.includes(term));
      if (!el.hidden) count++;
    }
    $('#empty').hidden = !!count;
    $('#count').textContent = t(count + ' of ' + records.length, count + ' / ' + records.length);
    if (save) update({ q: inputs.q.value, group: inputs.group?.value || '',
      period: inputs.period?.value || '', axioms: inputs.axioms.value }, 'lean');
  }
  function clear() {
    for (const input of Object.values(inputs)) input.value = '';
    refresh(false);
  }
  function openLinked() {
    const selected = document.getElementById(location.hash.slice(1));
    if (selected?.matches('.decl[hidden]')) {
      clear();
      update({ q: '', group: '', period: '', axioms: '' });
      selected.scrollIntoView({ block: 'start' });
    }
  }
  window.addEventListener('hashchange', openLinked);
  for (const input of Object.values(inputs)) input.addEventListener('input', () => refresh());
  $('#clear').onclick = () => { clear(); refresh(); inputs.q.focus(); };
  refresh(false);
  openLinked();
  document.documentElement.classList.add('interactive');
})();
