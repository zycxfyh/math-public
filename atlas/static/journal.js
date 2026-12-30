(() => {
  'use strict';
  const { $, all, norm, reset, t, update } = globalThis.UI;
  const filters = {q: $('#search'), area: $('#area'), kind: $('#kind')};
  reset(filters);
  const events = all('article.event').map(item => ({
    item, areas: item.dataset.areas.split(' '), kinds: item.dataset.kinds.split(' '),
    index: norm(item.textContent + ' ' + item.dataset.areas)
  }));
  function apply() {
    const q = filters.q.value, area = filters.area.value, kind = filters.kind.value;
    const terms = norm(q).split(' ').filter(Boolean);
    let shown = 0;
    for (const {item, areas, kinds, index} of events) {
      item.hidden = !!((area && !areas.includes(area)) || (kind && !kinds.includes(kind)) ||
        terms.some(term => !index.includes(term)));
      if (!item.hidden) shown++;
    }
    $('#matches').textContent = shown + ' / ' + events.length + t(' commits', ' 次提交');
    $('#nothing').hidden = shown !== 0;
    update({q, area, kind});
  }
  for (const input of Object.values(filters)) input.addEventListener('input', apply);
  $('#reset').addEventListener('click', () => {
    for (const input of Object.values(filters)) input.value = '';
    apply();
    filters.q.focus();
  });
  apply();
  document.documentElement.classList.add('interactive');
})();
