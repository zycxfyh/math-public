(() => {
  'use strict';
  const { t, $, all, params, int, update, download } = UI;
  const { page, ref } = document.body.dataset;
  const root = 'https://github.com/zycxfyh/math-public/blob/' + ref + '/';
  const svg = (tag, attrs, label) => {
    const node = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value);
    if (label != null) node.textContent = label;
    return node;
  };
  const pressed = (button, yes) => button.setAttribute('aria-pressed', String(yes));
  const num = value => value.toLocaleString('en-US');
  const output = (selector, value) => { $(selector).textContent = value; };
  function lines(selector, rows) {
    $(selector).replaceChildren(...rows.map(([name, value]) => {
      const row = document.createElement('div');
      const dt = document.createElement('span'), dd = document.createElement('strong');
      dt.textContent = name;
      dd.textContent = value;
      row.append(dt, dd);
      return row;
    }));
  }
  function exportResult(record) {
    $('#poster-status').textContent = '';
    $('#download').onclick = () => download({ experiment: page, revision: ref, ...record }, page + '.json');
    $('#poster').onclick = () => savePoster(record);
  }

  function cayley() {
    let graph, index;
    const plot = $('#graph'), edge = $('#edge'), buttons = all('#examples button');
    const colors = ['#b43c1b', '#07664c', '#317ba3', '#94a5a0'];
    function paint(id) {
      const { order, edges, matrix } = graph;
      const dist = matrix[id];
      const counts = [0, 1, 2, 3].map(d => dist.filter(x => x === d).length);
      const text = i => edges[i].join(' ↔ ');
      output('#edge-name', text(id));
      edge.value = String(id);
      edge.setAttribute('aria-valuetext', text(id));
      const xy = (v, r = 187) => {
        const angle = v * 2 * Math.PI / order;
        return [220 + r * Math.sin(angle), 220 - r * Math.cos(angle)];
      };
      plot.replaceChildren();
      // Draw distant edges first, keeping the selected edge visible.
      const stack = edges.map((_, i) => i).sort((a, b) => dist[b] - dist[a]);
      for (const i of stack) {
        const [v, w] = edges[i], [x1, y1] = xy(v), [x2, y2] = xy(w), d = dist[i];
        const segment = svg('line', { x1, y1, x2, y2, stroke: colors[d],
          'stroke-width': [5, 3, 1.9, 1.35][d], opacity: [1, 1, 0.84, 0.7][d] });
        const hit = svg('line', { x1, y1, x2, y2, stroke: 'transparent', 'stroke-width': 9 });
        hit.append(svg('title', {}, text(i) + ' · d = ' + d));
        hit.addEventListener('click', () => paint(i));
        plot.append(segment, hit);
      }
      for (let v = 0; v < order; v++) {
        const [cx, cy] = xy(v), [x, y] = xy(v, 208);
        const selected = edges[id].includes(v);
        plot.append(svg('circle', { cx, cy, r: selected ? 6 : 4.2, fill: selected ? colors[0] : '#0e3535',
          stroke: '#fff', 'stroke-width': 1.3 }), svg('text', { x, y: y + 4.5, 'text-anchor': 'middle' }, v));
      }
      $('#legend').replaceChildren(...counts.map((n, d) => {
        const span = document.createElement('span');
        const dot = document.createElement('i');
        dot.className = 'dot';
        dot.style.background = colors[d];
        span.append(dot, 'd' + '₀₁₂₃'[d] + ' · ' + n);
        return span;
      }));
      lines('#edge-summary', [
        [t('One farthest edge', '最远边示例'), text(dist.indexOf(graph.diameter))],
        [t('Closed 7-step walks from 0', '从 0 出发的 7 步闭游走'), num(graph.walks)],
        [t('Bipartite', '二分图'), graph.bipartite ? t('Yes', '是') : t('No', '否')],
      ]);
      const n = edges.length * (edges.length - 1) / 2;
      output('#checked', t('Checked all ' + num(n) + ' unordered edge pairs', '已检查全部 ' + num(n) + ' 对不同边'));
      update({ graph: index, edge: id });
      exportResult({ order, steps: graph.steps, edges, start: edges[id], distances: dist,
        lineDiameter: graph.diameter, closedWalks7: graph.walks, bipartite: graph.bipartite });
    }
    function select(i, start = 0) {
      graph = MathAtlas.cayley(i);
      index = i;
      buttons.forEach((b, j) => pressed(b, i === j));
      edge.max = graph.edges.length - 1;
      output('#diameter', graph.diameter);
      output('#geometry', t(graph.order + ' vertices · ' + graph.edges.length + ' edges · degree ' + graph.steps.length * 2,
        graph.order + ' 个顶点 · ' + graph.edges.length + ' 条边 · 度数 ' + graph.steps.length * 2));
      paint(Math.min(start, Number(edge.max)));
    }
    buttons.forEach((b, i) => { b.onclick = () => select(i); });
    edge.oninput = () => paint(Number(edge.value));
    select(int('graph', 0, 0, 3), int('edge', 0, 0, 113));
  }

  function cube() {
    const witness = MathAtlas.cube(globalThis.CubeTable), mask = $('#mask');
    const reader = $('#local-row').getAttribute('href');
    const { compare, histogram, examples: improved } = CoverCensus.census(globalThis.CubeTable.planes);
    const vertices = all('[data-v]'), examples = all('[data-mask]');
    const hex = n => n.toString(16).toUpperCase().padStart(4, '0');
    let current = 0;
    let optimal = params.get('mode') === 'minimum';
    const display = CubeView(v => vertices[v].click());
    const bars = histogram.map((count, k) => {
      const li = document.createElement('li'), label = document.createElement('span');
      const track = document.createElement('i'), total = document.createElement('b');
      label.textContent = k;
      total.textContent = num(count);
      track.style.setProperty('--fill', (100 * count / Math.max(...histogram)) + '%');
      li.append(label, track, total);
      $('#histogram').append(li);
      return li;
    });
    output('#savings', t('For ' + num(improved.length) + ' sets, two planes can do the work of three if they are allowed to share vertices. Try the seven vertices of 0357. Both planes pass through vertex 0.',
      '在 ' + num(improved.length) + ' 个集合上，允许超平面共享顶点可以把 3 个减到 2 个。试试 0357 的 7 个顶点，两个超平面都经过顶点 0。'));
    function equation(c) {
      let s = '';
      c.slice(0, 4).forEach((v, i) => {
        if (!v) return;
        const sign = v < 0 ? '−' : '+';
        s += s ? ' ' + sign + ' ' : (v < 0 ? '−' : '');
        s += (Math.abs(v) === 1 ? '' : Math.abs(v)) + 'x' + '₁₂₃₄'[i];
      });
      return s + ' = ' + String(c[4]).replace('-', '−');
    }
    function highlight(i) {
      for (const b of vertices) b.classList.toggle('muted', i >= 0 && !b.dataset.members.includes(String(i)));
    }
    function render(target, typing = false) {
      const w = witness(target);
      const best = compare(w), shown = optimal ? best.planes : w.planes;
      const joint = [];
      pressed($('#original'), !optimal);
      pressed($('#optimum'), optimal);
      bars.forEach((li,k) => li.setAttribute('aria-current', String(k === best.minimum)));
      current = target;
      if (!typing) mask.value = hex(target);
      for (const b of examples) pressed(b, b.dataset.mask === hex(target).toLowerCase());
      let n = 0;
      vertices.forEach((button, v) => {
        const members = shown.flatMap((p,i) => p.mask & 1 << v ? [i] : []);
        const i = members[0] ?? -1;
        if (members.length > 1) joint.push(v);
        button.dataset.members = members.join(',');
        button.dataset.plane = i;
        button.classList.toggle('shared', members.length > 1);
        pressed(button, i >= 0);
        if (i >= 0) n++;
      });
      highlight(-1);
      output('#selected', t(n + ' of 16 vertices', '已选 ' + n + ' / 16 个顶点'));
      output('#planes', t(shown.length + (shown.length === 1 ? ' plane' : ' planes'),
        shown.length + ' 个超平面'));
      const list = $('#equations');
      list.replaceChildren();
      shown.forEach((p, i) => {
        const row = document.createElement('button');
        row.dataset.plane = i;
        const eq = document.createElement('span'), dot = document.createElement('i'), id = document.createElement('small');
        eq.textContent = equation(p.coefficients);
        dot.className = 'dot';
        id.textContent = '#' + p.id;
        row.append(dot, eq, id);
        row.setAttribute('aria-label', eq.textContent + ' ' + id.textContent + t(', highlight vertices', '，突出显示顶点'));
        const on = () => highlight(i), off = () => highlight(-1);
        row.onpointerenter = on;
        row.onpointerleave = off;
        row.onfocus = on;
        row.onblur = off;
        row.onclick = () => highlight(i);
        list.append(row);
      });
      output('#bound', !target ? t('The empty collection covers the empty set.', '空集合可由空超平面族覆盖。')
        : w.extremal ? t('Exactly four are necessary. The selected set omits a single vertex.', '只缺一个顶点，所需的最少数量恰为 4。')
        : joint.length ? t('The two planes share ' + joint.map(v => 'v' + v).join(', ') + '. The original uses three disjoint traces.',
          '两个超平面共享顶点 ' + joint.join('、') + '。原证书用了 3 个超平面，覆盖的顶点互不重叠。')
        : best.intersection ? t('The stored row uses three planes. Choose Computed minimum to see a cover with two.',
          '原证书使用 3 个超平面。切换到“最小覆盖”可查看只用 2 个的方案。')
        : t('The stored cover also attains the computed minimum. Select an equation to highlight its vertices.',
          '原证书也达到了计算出的最小值。选择方程可突出显示相应顶点。'));
      output('#families', t('Optimal trace families · ' + num(best.optimalTraceFamilies) + ' (computed)',
        '最优方案数 · ' + num(best.optimalTraceFamilies) + '（补充计算）'));
      output('#checked', t('Union matches the target on all 16 vertices', '全部 16 个顶点的覆盖情况与目标一致'));
      const path = 'lean/p064-exact-cover4/' + w.file + '#L' + w.line;
      $('#row').href = root + path;
      $('#local-row').href = reader + '?file=' + path;
      output('#row', w.file + '#L' + w.line + ' ↗');
      update({ mask: hex(target), mode: optimal ? 'minimum' : '' });
      display(target,shown);
      exportResult({ ...w, displayed: optimal ? 'supplemental' : 'original', supplemental: best,
        source: root + path, coordinates: 'x1..x4 are bits 0..3 of vertex v',
        coefficients: '[a,b,c,d,rhs] represents ax1 + bx2 + cx3 + dx4 = rhs' });
    }
    function describeVertex(button) {
      const v = vertices.indexOf(button);
      if (v < 0) {
        output('#vertex', t('Vertex i uses the four bits of i, starting with the low bit.', '顶点 i 的坐标从 i 的最低位起依次读取。'));
        return;
      }
      const status = current & (1 << v) ? t(' · selected', ' · 已选') : t(' · omitted', ' · 未选');
      output('#vertex', 'v' + v + ' = ' + button.title + status);
    }
    vertices.forEach((button, v) => {
      const describe = () => describeVertex(button);
      button.onclick = () => { render(current ^ (1 << v)); describe(); };
      button.onfocus = button.onpointerenter = describe;
      button.onpointerleave = () => describeVertex(document.activeElement);
      button.onblur = () => describeVertex($('[data-v]:hover'));
    });
    examples.forEach(b => { b.onclick = () => {
      optimal = b.dataset.mask === '0357';
      render(parseInt(b.dataset.mask, 16));
    }; });
    $('#original').onclick = () => { optimal = false; render(current); };
    $('#optimum').onclick = () => { optimal = true; render(current); };
    $('#another').onclick = () => {
      optimal = true;
      render(improved[(improved.indexOf(current) + 1) % improved.length]);
      $('#optimum').focus();
    };
    $('#random').onclick = () => render(Math.floor(Math.random() * 65536));
    const valid = value => /^[0-9a-f]{1,4}$/i.test(value);
    mask.oninput = () => { if (valid(mask.value)) render(parseInt(mask.value, 16), true); };
    mask.onchange = () => { mask.value = hex(current); };
    mask.onkeydown = e => { if (e.key === 'Enter') mask.blur(); };
    $('#audit').onclick = () => {
      let four = 0;
      for (let i = 0; i < 65536; i++) {
        const row = witness(i);
        compare(row);
        if (row.planes.length === 4) four++;
      }
      output('#audit-result', t('65,536 exact unions checked. ' + four + ' use four planes. Browser calculation only.',
        '65,536 组并集均吻合，其中 ' + four + ' 组使用 4 个超平面。仅为浏览器计算。'));
    };
    const initial = params.get('mask');
    render(valid(initial) ? parseInt(initial, 16) : 65534);
  }

  function shores() {
    const selects = ['k', 'm', 'p'].map(k => $('#' + k));
    const plot = $('#plot'), slider = $('#shore'), buttons = all('[data-case]');
    let result;
    function show(a) {
      const { k, m, p, score, quotas, counts, winners, points, maximum } = result;
      const n = k * m, quota = quotas(a);
      slider.value = a;
      output('#shore-val', a + ' + ' + (n - a));
      slider.setAttribute('aria-valuetext', a + ' + ' + (n - a));
      output('#maximum', num(maximum));
      output('#winners', t('All maximizing shores', '使得分最大的一侧顶点数') + ' · ' + winners.join(', '));
      lines('#quota', [
        [t('Score at a = ', '幂和 a = ') + a, num(score[a])],
        [t('One minimizing quota', '最优配额示例'), '(' + quota.join(', ') + ')'],
        [t('Labelled minimizers', '带标号最优配额数'), num(counts[a])],
      ]);
      const x = i => 32 + 576 * i / n, y = i => 265 - 225 * Number(score[i]) / Number(maximum);
      plot.replaceChildren();
      for (let j = 0; j <= k; j++) {
        plot.append(svg('line', { x1: x(j*m), x2: x(j*m), y1: 20, y2: 265, class: 'guide' }));
        plot.append(svg('text', { x: x(j*m), y: 293, 'text-anchor': 'middle' }, j*m));
      }
      plot.append(svg('line', { x1: 32, x2: 608, y1: 40, y2: 40, class: 'level' }));
      const path = score.map((_, i) => x(i).toFixed(3) + ',' + y(i).toFixed(3)).join(' ');
      plot.append(svg('polygon', { points: path, fill: '#dcebe5' }),
        svg('polyline', { points: path, fill: 'none', stroke: '#126c60', 'stroke-width': 3 }));
      for (const i of points.keys()) {
        plot.append(svg('circle', { cx: x(i), cy: y(i), r: 5.2, fill: '#09796a' }));
      }
      for (const i of winners) {
        plot.append(svg('circle', { cx: x(i), cy: y(i), r: 7, fill: '#c34f2a', stroke: '#fff', 'stroke-width': 2 }));
      }
      plot.append(svg('line', { x1: x(a), x2: x(a), y1: 20, y2: 265, stroke: '#222e42', 'stroke-width': 1.5 }),
        svg('circle', { cx: x(a), cy: y(a), r: 10, fill: 'none', stroke: '#222e42', 'stroke-width': 2.8 }));
      for (const b of all('#candidate-list button')) pressed(b, Number(b.value) === a);
      update({ k, m, p, a });
      exportResult({ k, m, p, candidates: [...points], winners, maximum, a, quota,
        labelledMinimizers: counts[a], scores: score, convention: 'Exact powered scores as decimal strings' });
    }
    function calculate(k, m, p, a) {
      result = MathAtlas.shores(k, m, p);
      for (const option of all('#m option.extra')) option.remove();
      if (m > 48) {
        const opt = new Option(String(m), String(m));
        opt.className = 'extra';
        $('#m').add(opt);
      }
      [k, m, p].forEach((v, i) => { selects[i].value = v; });
      for (const b of buttons) pressed(b, b.dataset.case === [k,m,p].join(','));
      slider.max = k * m;
      const c = $('#candidate-list');
      c.textContent = t('Smaller-shore candidates', '较小侧候选值');
      for (const i of result.points.keys()) {
        const btn = document.createElement('button');
        btn.value = i;
        btn.textContent = i;
        btn.onclick = () => show(i);
        c.append(btn);
      }
      output('#checked', t('Candidate test agrees with all ' + (k*m+1) + ' DP scores on the maximum and ties.',
        '候选算法与 ' + (k*m+1) + ' 个动态规划得分给出的最大值及并列情况一致。'));
      show(a ?? result.winners[0]);
    }
    for (const b of buttons) b.onclick = () => calculate(...b.dataset.case.split(',').map(Number));
    for (const s of selects) s.onchange = () => {
      let [k, m, p] = selects.map(e => Number(e.value));
      if (m > 48 && (p !== 3 || k !== 3)) m = 48;
      calculate(k, m, p);
    };
    slider.oninput = () => show(Number(slider.value));
    plot.onclick = event => {
      const p = new DOMPoint(event.clientX, event.clientY).matrixTransform(plot.getScreenCTM().inverse());
      const fraction = Math.max(0, Math.min(1, (p.x - 32) / 576));
      show(Math.round(fraction * result.k * result.m));
    };
    const k = int('k', 4, 3, 8), p = int('p', 1, 1, 8);
    let m = int('m', 6, 2, 622);
    if (m > 48 && !(k === 3 && p === 3 && m >= 621)) m = 6;
    calculate(k, m, p, int('a', null, 0, k*m));
  }

  function clique() {
    const plot = $('#witness'), buttons=all('#omit button');
    const ring=$('#ring'), five=$('#five');
    let drop=buttons.find(b=>b.dataset.drop===params.get('drop'))?.dataset.drop || 'triangles';
    ring.checked=params.get('ring')==='1';
    five.checked=params.get('five')==='1';
    function draw() {
      const blocks=drop==='triangles';
      const joined=blocks && ring.checked, exact=blocks && five.checked;
      const g=CliqueLab.generate(drop,exact,joined);
      const r=CliqueLab.certify(g);
      if (r.failures.join() !== (drop==='none' ? '' : drop) || Boolean(r.clique)!==(drop==='none'))
        throw new Error('Unexpected graph or hypothesis check');
      $('#construct').hidden=!blocks;
      for (const b of buttons) b.setAttribute('aria-pressed', String(b.dataset.drop===drop));
      const focus=new Set(r.triangles?.flat() || r.claw || r.clique ||
        (drop==='degree' ? [54,0,1] : [0,1,2,3,4]));
      const colored=new Set(g.added);
      const faint=drop==='none' ? .07 : drop==='claw' ? .24 : .8;
      const bg=svg('g',{}), fg=svg('g',{});
      for (const pair of g.edges) {
        const [a,b]=pair, [x1,y1]=g.points[a], [x2,y2]=g.points[b];
        const hit=focus.has(a) && focus.has(b);
        (hit ? fg : bg).append(svg('line', { x1,y1,x2,y2, 'data-edge':a+'-'+b,
          stroke:hit ? '#b64321' : colored.has(pair) ? '#006755' : '#528b80',
          'stroke-width':hit ? 3.8 : colored.has(pair) ? 3 : blocks ? 1.7 : 1.3, opacity:hit ? 1 : faint }));
      }
      plot.replaceChildren(bg,fg);
      g.points.forEach(([cx,cy],i)=>{
        const hit=focus.has(i);
        const node=svg('circle',{cx,cy,r:hit ? 6.2 : drop==='claw' ? 3.2 : 4.9,
          fill:hit ? '#ad391e' : '#133b37',stroke:'white','stroke-width':1});
        node.append(svg('title',{}, t('Vertex ','顶点 ')+i));
        plot.append(node);
      });
      if (blocks || drop==='degree') {
        plot.append(svg('text',{x:0,y:7,'class':'order-main','text-anchor':'middle'},g.order));
        plot.append(svg('text',{x:0,y:38,'class':'order-label','text-anchor':'middle'},t('VERTICES','个顶点')));
      }
      const facts=t(g.order+' vertices · '+g.edges.length+' edges · '+r.components+(r.components===1?' component':' components'),
        g.order+' 个顶点 · '+g.edges.length+' 条边 · '+r.components+' 个连通分量');
      output('#graph-facts',facts);
      output('#verdict',r.clique ? t('Six-clique found','找到六点团') : t('No six-clique','没有六点团'));
      const name = {
        triangles: (exact ? '11 × K₅' : '14 × K₄') + (joined ? t(' · reconnected in a ring',' · 换边连成环') : t(' · disjoint blocks',' · 各组互不相连')),
        claw: t('Complete bipartite graph K₃,₅₂','完全二分图 K₃,₅₂'),
        degree: t('Cycle C₅₅','圈图 C₅₅'),
        order: t('Complete graph K₅','完全图 K₅'),
        none: t('Complete graph K₅₅','完全图 K₅₅')
      }[drop];
      output('#caption',name);
      plot.setAttribute('aria-label', name+' · '+facts);
      const keys=['order','degree','claw','triangles'];
      const values=[g.order, r.minimum, r.claw ? t('Fails','不满足') : t('Holds','满足'),
        r.triangles ? t('Fails','不满足') : t('Holds','满足')];
      lines('#checks',keys.map((k,i)=>[buttons.find(b=>b.dataset.drop===k).textContent,
        (r.conditions[k] ? '✓ ' : '✗ ')+values[i]]));
      all('#checks > div').forEach((div,i)=>div.classList.toggle('omitted',!r.conditions[keys[i]]));
      const why={
        triangles:t('The two highlighted triangles have no edge between them. No six vertices form a clique.',
          '标亮的两个三角形之间没有任何边。整张图里找不到六个两两相邻的顶点。'),
        claw:t('Each leaf is adjacent to the center, but no two leaves are adjacent. A bipartite graph has no triangles.',
          '标亮的三个叶子都与中心相邻，彼此却没有边。二分图中没有三角形。'),
        degree:t('Every vertex has just two neighbors. The cycle has no triangles and no claw.',
          '每个顶点恰有两个邻点。这个圈图既没有三角形，也没有爪。'),
        order:t('Five vertices are too few for a six-clique. This tests removing the size condition entirely, not lowering it by one.',
          '五个顶点容不下六点团。这里删去整个顶点数条件，不能据此判断 54 个顶点时的情形。'),
        none:t('All four conditions hold. The highlighted vertices give one six-clique. The theorem covers every graph satisfying the conditions.',
          '四个条件全部满足。标亮的六个顶点组成一个团。原定理对所有满足条件的图都成立。')
      }[drop];
      output('#why',why);
      const ids=r.triangles ? r.triangles.map(xs=>'('+xs.join(', ')+')').join('  ·  ')
        : (r.claw || r.clique || [...focus]).join(', ');
      output('#witness-detail',t('Highlighted vertices · ','标亮的顶点 · ')+ids);
      const original=blocks && !exact && !joined;
      output('#qualification',original ?
        t('These fourteen disjoint K₄ blocks are the graph in the Lean counterexample below.',
          '这 14 个互不相交的四点团来自下方 Lean 反例。') :
        t('The browser checks this example from its edges. The linked Lean counterexample uses fourteen disjoint K₄ blocks.',
          '当前例子由浏览器依据边表核对。下方 Lean 反例采用 14 个互不相交的四点团。'));
      update({drop:blocks ? '' : drop, five:exact ? 1 : '', ring:joined ? 1 : ''});
      exportResult({drop, five:exact, ring:joined, vertex_base:0, edges:g.edges, added:g.added, removed:g.removed,
        checks:r, method:'finite_graph_search', lean_example:original ? 'P074.two_triangle_guard_essential' : null});
    }
    for (const b of buttons) b.onclick=()=>{drop=b.dataset.drop; draw();};
    ring.onchange=five.onchange=draw;
    draw();
  }

  function fail() {
    $('#experiment').hidden = true;
    $('#failure').hidden = false;
    output('#failure', t('Calculation stopped. Reload the page to retry or inspect the linked source directly.',
      '计算已停止。请重新加载页面，或直接查看所链接的源码。'));
  }
  window.addEventListener('error', fail);
  try {
    ({ cube, cayley, shores, clique })[page]();
    const offline = location.protocol === 'file:';
    const label = offline ? t('Copy parameters', '复制参数') : t('Copy link', '复制链接');
    output('#share', label);
    $('#share').onclick = async () => {
      try {
        await navigator.clipboard.writeText(UI.share());
        output('#share', t('Copied', '已复制'));
        setTimeout(() => output('#share', label), 1400);
      } catch {
        window.prompt(label, UI.share());
      }
    };
    document.documentElement.classList.add('interactive');
  } catch (err) {
    fail();
    throw err;
  }
})();
