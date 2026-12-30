// Draw the selected finite example locally. The QR contains a canonical public
// URL built from the validated calculation, never document.location or extra parameters.
(() => {
  'use strict';
  const { t, $, zh, params } = UI;
  const { page, ref } = document.body.dataset;
  const ink = '#123233', green = '#09685e', rust = '#aa421f', paper = '#fcfbf7';
  const sans = '"Segoe UI", "Microsoft YaHei", "Noto Sans CJK SC", sans-serif';
  const serif = 'Georgia, "Times New Roman", "Songti SC", SimSun, serif';
  const mono = 'Consolas, "SFMono-Regular", monospace';
  function words(ctx, str, x, y, width, size, color = ink, font = sans, weight = 400) {
    ctx.font = weight + ' ' + size + 'px ' + font;
    const measured = ctx.measureText(str).width;
    if (measured > width) ctx.font = weight + ' ' + Math.floor(size * width / measured) + 'px ' + font;
    ctx.fillStyle = color;
    ctx.fillText(str, x, y);
  }
  function qr(ctx, href) {
    const code = qrcode(0, 'M');
    code.addData(href, 'Byte');
    code.make();
    const n = code.getModuleCount(), step = Math.floor(224 / (n + 8));
    const offset = Math.floor((224 - n * step) / 2);
    if (step < 3 || offset < 4 * step) throw new Error('Insufficient QR resolution');
    ctx.fillStyle = '#fff';
    ctx.fillRect(64, 525, 224, 224);
    ctx.fillStyle = ink;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      if (code.isDark(i,j)) ctx.fillRect(64 + offset + j * step, 525 + offset + i * step, step, step);
    }
  }
  function matrix(ctx, data) {
    const colors = [green, rust, '#345e98', '#734880'];
    const planes = data.displayed === 'original' ? data.planes : data.supplemental.planes;
    ctx.save();
    ctx.textAlign = 'center';
    for (let v = 0; v < 16; v++) {
      const members = planes.flatMap((p,i) => p.mask & 1 << v ? [i] : []);
      const x = 976 + (v % 4) * 142, y = 232 + Math.floor(v / 4) * 132;
      ctx.beginPath();
      ctx.arc(x,y,47,0,2*Math.PI);
      ctx.fillStyle = members.length ? colors[members[0]] : '#fafffd';
      ctx.fill();
      ctx.lineWidth = 2;
      ctx.strokeStyle = members.length ? colors[members[0]] : '#a4bab0';
      ctx.stroke();
      for (const [i, color] of members.slice(1).entries()) {
        ctx.beginPath();
        ctx.arc(x,y,53+i*5,0,2*Math.PI);
        ctx.lineWidth = 5;
        ctx.strokeStyle = colors[color];
        ctx.stroke();
      }
      words(ctx, String(v), x, y+11, 72, 35, members.length ? '#fff' : '#627671', mono);
    }
    words(ctx, t('One color per trace. Rings mark overlaps.', '每种颜色表示一个截集，外圈标出重叠。'),
      1189, 742, 620, 24, green);
    ctx.restore();
  }
  async function diagram(ctx, source) {
    // Only the locally constructed SVG, with its presentation made explicit.
    const svg = source.cloneNode(true);
    for (const e of svg.querySelectorAll('[stroke="transparent"], title')) e.remove();
    for (const e of svg.querySelectorAll('text')) {
      const main = e.classList.contains('order-main'), sub = e.classList.contains('order-label');
      e.setAttribute('font-family', main ? serif : mono);
      e.setAttribute('font-size', main ? 72 : sub ? 15 : page === 'shores' ? 17 : 14);
      e.setAttribute('fill', sub ? green : ink);
    }
    for (const e of svg.querySelectorAll('.guide')) e.setAttribute('stroke', '#b9ccc4');
    for (const e of svg.querySelectorAll('.level')) {
      e.setAttribute('stroke', rust);
      e.setAttribute('stroke-dasharray', '4 5');
    }
    const w = page === 'shores' ? 670 : 618;
    const h = w * svg.viewBox.baseVal.height / svg.viewBox.baseVal.width;
    svg.setAttribute('width', w * 2);
    svg.setAttribute('height', Math.round(h * 2));
    const image = new Image();
    image.src = 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(new XMLSerializer().serializeToString(svg));
    await image.decode();
    ctx.drawImage(image, 1189-w/2, (page === 'shores' ? 420 : 451)-h/2, w,h);
    if (page === 'shores') {
      ctx.textAlign = 'center';
      words(ctx, t('Winning sizes in orange. Your selection is circled.', '橙色点标出最大值，圆圈标出当前选择。'),
        1189, 667, 640, 24, green);
      ctx.textAlign = 'left';
    }
  }
  function facts(r) {
    switch (page) {
    case 'clique':
      return [t('04    /    SIX-CLIQUE CHALLENGE', '04    /    六点团挑战'),
        $('#verdict').textContent, $('#caption').textContent,
        $('#graph-facts').textContent,
        t('Minimum degree ', '最小度 ') + r.checks.minimum + '    ·    ' +
        (r.checks.claw ? t('Induced claw', '存在诱导爪') : t('Claw-free', '无诱导爪'))];
    case 'cube': {
      const original = r.displayed === 'original', k = original ? r.planes.length : r.supplemental.minimum;
      const n = r.target.toString(2).split('1').length - 1;
      return [t('02    /    FOUR-CUBE COVERS', '02    /    四维立方体覆盖'),
        t(k + (k === 1 ? ' hyperplane' : ' hyperplanes'), k + ' 个超平面'),
        original ? t('Stored Lean certificate', 'Lean 原始证书') : t('Minimum with overlap allowed', '允许重叠时的最小覆盖'),
        t('Mask ', '掩码 ') + params.get('mask') + '    ·    ' + t(n + ' / 16 vertices', '选中 ' + n + ' / 16 个顶点'),
        t('Disjoint minimum ', '无重叠最小值 ') + r.planes.length + '    ·    ' +
        t('Unrestricted ', '允许重叠 ') + r.supplemental.minimum];
    }
    case 'cayley':
      return [t('01    /    CAYLEY GRAPHS', '01    /    Cayley 图'),
        t(r.edges.length + ' edges', r.edges.length + ' 条边'),
        t('Line diameter ', '线图直径 ') + r.lineDiameter + '    ·    ' +
        t('Degree ', '度数 ') + r.steps.length*2,
        t('Modulo ', '模 ') + r.order + '    ·    ' + r.steps.map(x => '±' + x).join(', '),
        t('Distance from edge ', '从此边出发计算距离 ') + r.start.join(' ↔ ')];
    case 'shores':
      return [t('03    /    BALANCED PARTITIONS', '03    /    平衡分割'),
        t('Best shore sizes', '最优侧大小'),
        r.winners.length <= 6 ? r.winners.join('  ·  ') : t(r.winners.length + ' tied maxima', r.winners.length + ' 个并列最大值'),
        'k = ' + r.k + '    ·    m = ' + r.m + '    ·    p = ' + r.p,
        t('Selected split ', '当前选择 ') + r.a + ' + ' + (r.k*r.m - r.a)];
    }
  }
  function destination() {
    const keys = {cayley: ['graph','edge'], cube: ['mask','mode','view','yaw','pitch'], shores: ['k','m','p','a'],
      clique: ['drop','five','ring']}[page];
    const url = new URL(page + (zh ? '.zh' : '') + '.html', $('#poster').dataset.base);
    // labs.js normalizes these keys before enabling export.
    for (const key of keys) if (params.has(key)) url.searchParams.set(key,params.get(key));
    return url;
  }
  async function render(r) {
    const canvas = document.createElement('canvas');
    canvas.width = 1600;
    canvas.height = 900;
    const ctx = canvas.getContext('2d');
    const url = destination();
    ctx.fillStyle = paper;
    ctx.fillRect(0,0,canvas.width,canvas.height);
    ctx.fillStyle = '#d0dfd7';
    for (const y of [111,790]) ctx.fillRect(72,y,1456,2);
    ctx.fillStyle = '#edf3ee';
    ctx.beginPath();
    ctx.roundRect(840,137,698,628,16);
    ctx.fill();
    words(ctx, 'Proof Atlas', 72,78,560,50,ink,serif,700);
    ctx.textAlign = 'right';
    words(ctx, 'zycxfyh  /  math-public', 1526,74,800,26,green,mono);
    ctx.textAlign = 'left';
    const [chapter, title, caption, first, second] = facts(r);
    words(ctx, chapter, 74,187,690,25,rust,mono,600);
    words(ctx, title, 67,301,735,94,ink,serif);
    words(ctx, caption, 73,376,720,43,green,serif);
    words(ctx, first, 74,452,720,31);
    words(ctx, second, 74,500,720,31);
    qr(ctx, url.href);
    words(ctx,t('Scan to try this example', '扫码复现实验'), 309,615,485,32,green,sans,600);
    words(ctx,page + (zh ? '.zh' : '') + '.html', 309,660,485,26,ink,mono);
    words(ctx,url.search.slice(1) || t('default settings', '默认参数'),309,702,485,23,ink,mono);
    words(ctx,t('Browser calculation', '浏览器计算') + '    /    ' +
      t('Research revision ', '研究版本 ') + ref.slice(0,10),73,855,867,26,green,mono);
    ctx.textAlign = 'right';
    words(ctx,url.host + $('#poster').dataset.base.slice(url.origin.length),1526,855,615,26,green,mono);
    ctx.textAlign = 'left';
    if (page === 'cube' && params.get('view')==='3d') {
      ctx.drawImage($('#solid'),855,148,668,584);
      ctx.textAlign='center';
      words(ctx,t('Larger beads are selected. A box marks overlap.', '大球标出选中顶点，方块标出重叠。'),
        1189,735,630,24,green);
      ctx.textAlign='left';
    } else if (page === 'cube') matrix(ctx,r);
    else await diagram(ctx,$({cayley:'#graph',shores:'#plot',clique:'#witness'}[page]));
    // This fixed-size card is small. Encode immediately so a tab switch cannot
    // postpone the download until the browser grants an idle canvas callback.
    const png = canvas.toDataURL('image/png');
    if (!png.startsWith('data:image/png;base64,')) throw new Error('PNG encoding failed');
    return png;
  }
  globalThis.savePoster = async record => {
    const button = $('#poster'), status = $('#poster-status');
    button.disabled = true;
    status.textContent = t('Drawing…','正在绘制…');
    try {
      const a = document.createElement('a');
      a.href = await render(record);
      a.download = page + '-' + ref.slice(0,10) + '.png';
      a.click();
      status.textContent = t('PNG ready · 1600 × 900','图卡已生成 · 1600 × 900');
    } catch {
      status.textContent = t('Unable to render the PNG. Try exporting JSON.', '图卡绘制失败，可尝试导出 JSON。');
    } finally {
      button.disabled = false;
    }
  };
})();
