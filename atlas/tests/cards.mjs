// Four cut-apart questions. On the back, mirror column order for long-edge duplex.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {chromium} from 'playwright-core';
import qrcode from '../static/vendor/qrcode.js';
import '../static/math.js';
import '../static/clique.js';

const site = new URL('../../_site/',import.meta.url);
const out = new URL('../../_print/',import.meta.url);
const data = JSON.parse(fs.readFileSync(new URL('catalog.json',site),'utf8'));
const base = 'https://zycxfyh.github.io/math-public/';
const experiments = [
  ['cayley','graph=0&edge=8'],
  ['cube','mask=0357&mode=minimum&view=3d'],
  ['shores','k=3&m=622&p=3&a=933'],
  ['clique','five=1&ring=1']
];
const graphs = [0,1].map(MathAtlas.cayley);
const profiles = [621,622].map(m=>MathAtlas.shores(3,m,3));
const ring = CliqueLab.generate('triangles',true,true);
const audit = CliqueLab.certify(ring);
const selected = [0,1,2,4,6,8,9];
assert.deepEqual(graphs.map(g=>[g.order,g.edges.length,g.walks]),[[21,42,86],[21,42,84]]);
assert.deepEqual(profiles.map(p=>p.winners),[[384,1479],[933]]);
assert.equal(profiles[1].maximum,763444756676161n);
assert.deepEqual([audit.order,ring.edges.length,audit.minimum,audit.maximum,audit.components],[55,110,4,4,1]);
assert.deepEqual(audit.failures,['triangles']);
assert.equal(audit.clique,null);
assert.equal(selected.reduce((s,i)=>s | (1<<i),0),0x0357);
const vertices = Array.from({length:16},(_,i)=>i);
assert.deepEqual(vertices.filter(i=>!(i&9) || !(i&6)),selected);

const teal='#006559', ink='#123633', rust='#b74217';
const at=(x,y,r,a)=>[x+r*Math.cos(a),y+r*Math.sin(a)];
const line=([x,y],[u,v],c=teal,w=1.5)=>`<path d="M${x},${y}L${u},${v}" stroke="${c}" stroke-width="${w}" fill="none"/>`;
const dot=([x,y],r=3.2,c=ink)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}" stroke="white" stroke-width=".7"/>`;
const label=(x,y,value)=>`<text x="${x}" y="${y}" text-anchor="middle" fill="${ink}">${value}</text>`;
function pair() {
  return graphs.map(({edges,steps,order},i)=>{
    const cx=80+160*i;
    const pt=v=>at(cx,68,57,(v/order-.25)*2*Math.PI);
    return edges.map(([v,w])=>line(pt(v),pt(w),teal,1)).join('')+
      verticesOf(order).map(v=>dot(pt(v),3.4,v===0?rust:ink)).join('')+
      label(cx,150,'±1, ±'+steps[1]);
  }).join('');
}
function verticesOf(n) { return Array.from({length:n},(_,i)=>i); }
function cube() {
  // Two separate facets leave room for all labels when the reader cannot rotate the model.
  const coords=vertices.map(i=>[
    29+(i&1?68:0)+(i&2?34:0)+(i&8?160:0), 116-(i&4?68:0)-(i&2?28:0)
  ]);
  const lines=vertices.flatMap(i=>[1,2,4].filter(b=>!(b&i))
    .map(b=>line(coords[i],coords[i|b],teal,1.6)));
  const markers=coords.map(([x,y],i)=>{
    const hit=selected.includes(i);
    return `<circle cx="${x}" cy="${y}" r="11" stroke="${hit?rust:teal}" fill="${hit?rust:'white'}"/>
      <text x="${x}" y="${y+4.5}" fill="${hit?'white':ink}" text-anchor="middle">${i}</text>`;
  });
  return lines.join('')+markers.join('')+label(80,150,'x₄ = 0')+label(240,150,'x₄ = 1');
}
function plot() {
  const {score,winners,maximum}=profiles[0];
  const x=i=>17+286*i/(score.length-1);
  const points=score.map((v,i)=>x(i).toFixed(2)+','+(125-100*Number(v)/Number(maximum)).toFixed(2));
  return line([17,125],[303,125],'#819994',1)+
    `<polyline fill="none" stroke="${teal}" stroke-width="2.5" points="${points.join(' ')}"/>`+
    winners.map(i=>line([x(i),25],[x(i),125],rust,1)+dot([x(i),25],5,rust)+label(x(i),146,i)).join('')+
    label(160,17,'m = 621');
}
function banned(t) {
  const star=verticesOf(3).map(i=>at(76,70,51,(i/3-.25)*2*Math.PI));
  const clique=verticesOf(6).map(i=>at(239,67,49,i*Math.PI/3));
  return star.map(p=>line([76,70],p)+dot(p,5)).join('')+dot([76,70],5,rust)+
    clique.flatMap((p,i)=>clique.slice(0,i).map(q=>line(p,q))).join('')+clique.map(p=>dot(p,5)).join('')+
    label(76,144,t('Claw','爪'))+label(239,144,t('Six-clique','六点团'));
}

function qr(url) {
  const code=qrcode(0,'M');
  code.addData(url,'Byte');
  code.make();
  const n=code.getModuleCount(),size=n+8;
  // Keep the four-module quiet zone. Run-length encoding keeps the PDF small.
  let path='';
  for(let y=0;y<n;y++){
    for(let x=0;x<n;) {
      if(!code.isDark(y,x)){x++; continue;}
      const start=x;
      while(x<n && code.isDark(y,x)) x++;
      path+=`M${4+start} ${4+y}h${x-start}v1h${start-x}z`;
    }
  }
  return `<svg aria-hidden="true" class="qr" viewBox="0 0 ${size} ${size}"><path fill="#102d2c" d="${path}"/></svg>`;
}

function questions(t) {
  return [
    {
      topic:t('Cayley graphs','Cayley 图'),
      title:t('The same graph in disguise?', '换个编号就一样吗？'),
      prompt:t('Number the vertices 0 to 20. Join two if their difference modulo 21 is one of the steps below. Both graphs have 42 edges. Can you relabel one to get the other?',
        '给顶点编号 0 到 20。若两个编号之差模 21 属于图下方的步长，就连一条边。两张图各有 42 条边，能否只改顶点编号就把一张变成另一张？'),
      draw:pair,
      alt:t('Steps ±1 and ±6 on the left, ±1 and ±8 on the right.','左图步长为正负 1 和 6，右图为正负 1 和 8。'),
      hint:t('Start at vertex 0. How many ways can you return in exactly seven steps? Repeated edges are allowed.',
        '从顶点 0 出发，恰好走七步回到 0 有多少种走法？允许重复经过一条边。'),
      answer:t('86 walks against 84', '86 种与 84 种'),
      why:t(['Put a 1 at vertex 0 and a 0 at every other vertex. For seven rounds, simultaneously replace each number by the sum of its four neighbors’ numbers.',
        'Read vertex 0. The graph with steps ±1 and ±6 gives 86. The graph with steps ±1 and ±8 gives 84.',
        'Adding the same number to every label preserves adjacency in either graph, so every starting point has the same count. Relabeling preserves closed walks. The counts differ, so the graphs cannot be isomorphic.'],
        ['先在顶点 0 写下 1，其他顶点写 0。每一轮，把每个顶点的数换成四个邻点的数之和，所有顶点同时更新。做七轮。',
        '读出顶点 0 的数。步长为 ±1、±6 时得到 86，步长为 ±1、±8 时得到 84。',
        '把所有编号同时加上同一个数，再模 21，邻接关系保持不变。所以在同一张图中，从哪个顶点出发都得到相同的计数。重新编号不会改变闭游走数，两张图因此不同构。']),
      next:t('Compare the two 21-vertex examples.','切换两张 21 点图，核对七步闭游走数。')
    },
    {
      topic:t('The four-cube','四维立方体'),
      title:t('Seven corners. How many hyperplanes?', '七个顶点，几个超平面？'),
      prompt:t('Give each binary vertex the label x₁ + 2x₂ + 4x₃ + 8x₄. Cover vertices 0, 1, 2, 4, 6, 8 and 9 with as few affine hyperplanes as possible. Hit no other vertex.',
        '用 x₁ + 2x₂ + 4x₃ + 8x₄ 给四维单位立方体的顶点编号。只盖住 0、1、2、4、6、8、9 号顶点，不能碰到其余顶点，最少需要几个仿射超平面？'),
      draw:cube,
      alt:t('Two facets show the targets numbered 0, 1, 2, 4, 6, 8 and 9, mask 0357.','按第四坐标分开画出两个面，实心圆标出七个顶点，掩码为 0357。'),
      hint:t('Filled circles mark the targets. The planes may share a vertex. Work in the four original coordinates.',
        '实心圆是目标，允许超平面共用一个顶点。请在原来的四个坐标上列方程。'),
      answer:t('Two, sharing the origin', '两个，共用原点'),
      why:t(['On binary vertices, x₁ + x₄ = 0 selects 0, 2, 4 and 6. The equation x₂ + x₃ = 0 selects 0, 1, 8 and 9. Together they hit exactly the seven targets.',
        'A single hyperplane cannot work. It would contain the origin and all four unit vectors. Their affine span is the entire four-dimensional space.',
        'The original Lean row for mask 0357 uses three disjoint traces. This shorter cover allows an overlap. The experiment checks both rules separately.'],
        ['在二进制顶点中，x₁ + x₄ = 0 选出 0、2、4、6，x₂ + x₃ = 0 选出 0、1、8、9。两个截集只共用原点，合起来恰好覆盖七个目标。',
        '一个超平面不够。它必须同时包含原点与四个单位向量，而这五个点的仿射包已经是整个四维空间。',
        '掩码 0357 的 Lean 原始记录用了三个互不重叠的截集。这里允许重叠。实验会分别计算这两种规则下的最小值。']),
      next:t('Rotate the model. Count the box once.','旋转模型，重叠的方块只数一次。')
    },
    {
      topic:t('Balanced partitions','平衡分割'),
      title:t('Where does the peak move?', '最高点会移到哪儿？'),
      prompt:t('Split a complete bipartite graph with sides a and 3m − a into three groups of size m. Cube each group’s internal edge count. Minimize their sum for every a.',
        '完全二分图的两侧有 a 和 3m − a 个顶点。分成等大的三组，每组 m 个点。固定 a，让三组内部边数的立方和尽量小。'),
      draw:plot,
      alt:t('For m = 621 the peak positions are 384 and 1479.','每组 621 个点时，最高点在 384 和 1479。'),
      hint:t('At m = 621 the minimum is largest at a = 384 and 1479. For m = 622, do the sides still win or does the center win?',
        'm = 621 时，图中最小值在 a = 384 和 1479 处达到最大。m 增至 622，仍是两个侧峰最高，还是中间最高？'),
      answer:t('A single winner at 933', '只剩正中的 933'),
      why:t(['For m = 622 the two sides have 1,866 vertices in total. Only a = 933 reaches the maximum of the minimum scores, 763,444,756,676,161.',
        'A group taking x vertices from the first side has x(m − x) internal edges. Cube this number. For each total a, try every feasible x for the last group and add the best score for the remaining groups at a − x.',
        'This gives an integer check of all 1,867 positions. The switch from 621 to 622 is a comparison of two inputs.'],
        ['m = 622 时全图有 1,866 个顶点。只有 a = 933 达到最小幂和的最大值 763,444,756,676,161。',
        '一组从第一侧取 x 个顶点，组内边数就有 x(m − x) 条。把它的立方作为代价。固定总数 a，枚举最后一组能取的 x，再加上其余组分配 a − x 个点时的最小代价，取其中最小值。',
        '这样能用整数逐一核对 1,867 个位置。两组参数的比较展示了最优位置的一次变化。']),
      next:t('Switch between 621 and 622.','在 621 与 622 两种设置之间切换。')
    },
    {
      topic:t('Six-clique challenge','六点团挑战'),
      title:t('Can 55 vertices avoid both?', '55 个点，能避开两者吗？'),
      prompt:t('Find a connected graph on exactly 55 vertices. Each vertex must have four neighbors. Neither shape below may appear as an induced subgraph. Can it be done?',
        '找一张恰好有 55 个顶点的连通图，每个顶点都要有四个邻点。还要求下面两种图形都不能作为诱导子图出现。能做到吗？'),
      draw:()=>banned(t),
      alt:t('A center with three pairwise nonadjacent leaves, and six mutually adjacent vertices.','爪的三个叶子互不相邻。六点团中任意两个顶点都相邻。'),
      hint:t('A claw needs three mutually nonadjacent neighbors. Try connecting eleven groups of five vertices in a ring.',
        '诱导爪需要三个两两不相邻的邻点。试试把十一组各有五个点的图首尾相连。'),
      answer:t('A ring of eleven blocks', '十一组首尾成环'),
      why:t(['Start with eleven disjoint five-cliques. In each, remove the edge between two vertices L and R. Join each R to the next L, wrapping around at the end. All degrees are four.',
        'At L and R, the three inside neighbors form a triangle. At every other vertex the neighborhood lacks just one edge. No vertex has three pairwise nonadjacent neighbors.',
        'No cross-edge belongs to a triangle. Inside a block the largest clique has size four. This example allows two disjoint triangles with no edges between them, which the full theorem forbids.'],
        ['取十一个互不相交的五点团。每组删去一条边，给两个端点取名 L 和 R。把各组的 R 连到下一组的 L，最后一组再连回第一组。度数都恢复为 4。',
        '在 L 和 R 处，三个组内邻点组成三角形。其他顶点的邻点之间只缺一条边。所以没有三个两两不相邻的邻点。',
        '跨组边不属于任何三角形。组内的最大团只有四个点。这个例子允许出现两个互不接触、彼此没有连边的三角形，完整定理禁止这种情况。']),
      next:t('Inspect all 110 edges in the example.','检查这个补充构造中的 110 条边。')
    }
  ];
}

function layout(zh) {
  const end=zh?'.zh.html':'.html';
  const t=(a,b)=>zh?b:a;
  const cards=questions(t);
  const urls=experiments.map(([id,args])=>base+id+end+'?'+args);
  const tag=data.revision.slice(0,10);
  const title=t('Proof Atlas · Four questions to cut out','数学图谱 · 四张实验题卡');
  const duplex=t('A4 · Flip on long edge · Cut on dashes','A4 · 沿长边翻页 · 沿虚线裁开');
  function side(i,back) {
    const {topic,title,prompt,draw,alt,hint,answer,why,next}=cards[i];
    const link=urls[i].replaceAll('&','&amp;');
    const contents=back ? `<h2>${answer}</h2><div class="reason">${why.map(p=>'<p>'+p+'</p>').join('')}</div>
      <a class="jump" href="${link}">${qr(urls[i])}<div><b>${t('Open the experiment','扫码或点击打开实验')} ↗</b>
      <br>${next}<small>${experiments[i][0]+end}</small></div></a>`
      : `<h2>${title}</h2><p>${prompt}</p>
       <svg class="figure" role="img" aria-label="${alt}" viewBox="0 0 320 160">${draw()}</svg>
       <p class="hint"><b>${t('Try','提示')}</b> ${hint}</p>`;
    return `<article class="${back?'back':'front'}" data-index="${i+1}">
      <header><strong>0${i+1}</strong><span>${topic}</span><b>${back?t('Answer','解答'):t('Question','问题')}</b></header>
      ${contents}<footer><span>Proof Atlas</span><span>${back?t('Worked example','示例推演')+' · '+tag:duplex}</span></footer></article>`;
  }
  const css=fs.readFileSync(new URL('cards.css',import.meta.url),'utf8');
  const page=`<!doctype html><html lang="${t('en','zh-Hans')}"><meta charset="utf-8">
    <title>${title}</title><style>${css}</style><body><main>
    <section>${[0,1,2,3].map(n=>side(n,false)).join('')}</section>
    <section>${[1,0,3,2].map(n=>side(n,true)).join('')}</section></main></body></html>`;
  const keep=page.replaceAll('3m − a','3m − a').replaceAll('x(m − x)','x(m − x)');
  return {page:keep,urls,file:t('challenges.pdf','challenges.zh-CN.pdf')};
}

function auditPDF(bytes,urls) {
  const pdf=bytes.toString('latin1');
  assert.equal(pdf.match(/\/Type\s*\/Page\b/g)?.length,2,'Expected a single duplex sheet');
  for(const url of urls) assert.ok(pdf.includes(url),'Missing PDF link to '+url);
}

if(process.argv.includes('--check')) {
  for(const zh of [false,true]) {
    const {urls,file}=layout(zh);
    auditPDF(fs.readFileSync(new URL(file,site)),urls);
  }
  console.log('Checked four card examples, both PDF page counts and eight experiment links.');
} else {
  const bin=process.env.CHROME_BIN;
  const browser=await chromium.launch(bin?{executablePath:bin}:{channel:'chrome'});
  try {
    fs.mkdirSync(out,{recursive:true});
    const p=await browser.newPage({locale:'en-US',offline:true});
    await p.emulateMedia({media:'print'});
    for(const zh of [false,true]) {
      const {page,urls,file}=layout(zh);
      await p.setContent(page);
      await p.evaluate(()=>document.fonts.ready);
      const sheets=await p.locator('section').evaluateAll(pages=>pages.map(page=>
        [...page.querySelectorAll('article')].map(card=>{
          const rect=e=>e.getBoundingClientRect();
          const base=rect(card);
          const nodes=[...card.children];
          const gaps=nodes.slice(1).map((x,i)=>rect(x).top-rect(nodes[i]).bottom);
          return {
            n:+card.dataset.index,
            x:base.x+base.width/2,
            y:base.y+base.height/2-rect(page).y,
            gap:Math.min(...gaps),
            excess:Math.max(card.scrollWidth-card.clientWidth,card.scrollHeight-card.clientHeight)
          };
        })));
      const [front,back]=sheets;
      for (const a of front) {
        const b=back.find(c=>c.n===a.n);
        assert.ok(Math.abs(a.y-b.y)<.2 && Math.abs(a.x+b.x-210*96/25.4)<.5,'Check back-side alignment');
      }
      for (const c of sheets.flat()) {
        assert.ok(c.excess<=1 && c.gap>=3,'Card overflow or crowded type '+file+' '+JSON.stringify(c));
      }
      const bytes=await p.pdf({preferCSSPageSize:true,printBackground:true,tagged:true,outline:true});
      auditPDF(bytes,urls);
      fs.writeFileSync(new URL(file,out),bytes);
      console.log(file,bytes.length,'bytes. Mirrored pairs and links verified.');
    }
  } finally {
    await browser.close();
  }
}
