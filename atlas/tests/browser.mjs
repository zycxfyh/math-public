// Exercise a Pages-style subdirectory on loopback, then repeat critical flows on file://.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createServer } from 'node:http';
import { createRequire } from 'node:module';
import { extname, sep } from 'node:path';
import { chromium } from 'playwright-core';

const require = createRequire(import.meta.url);
const directory = new URL('../../_site/', import.meta.url);
const built = JSON.parse(fs.readFileSync(new URL('catalog.json', directory), 'utf8'));
const mime = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css',
  '.svg': 'image/svg+xml', '.json': 'application/json', '.bib': 'text/plain', '.csv': 'text/csv',
  '.txt': 'text/plain', '.pdf': 'application/pdf', '.yaml': 'application/yaml',
  '.xml': 'application/xml', '.atom': 'application/atom+xml', '.png': 'image/png', '.stl': 'model/stl' };
const assets = new Map(fs.readdirSync(directory, { recursive: true, withFileTypes: false })
  .filter(name => Object.hasOwn(mime, extname(name)))
  .map(name => ['/math-public/' + name.split(sep).join('/'), new URL(name.split(sep).join('/'), directory)]));
const server = createServer((req, res) => {
  const path = req.url.split('?')[0];
  if (req.method !== 'GET' || !assets.has(path)) return res.writeHead(404).end();
  res.writeHead(200, { 'Content-Type': mime[extname(path)] + '; charset=utf-8' });
  fs.createReadStream(assets.get(path)).pipe(res);
});
const chrome = process.env.CHROME_BIN;
const browser = await chromium.launch(chrome ? { executablePath: chrome } : { channel: 'chrome' });
await new Promise((resolve, reject) => server.once('error', reject).listen(0, '127.0.0.1', resolve));
let base = 'http://127.0.0.1:' + server.address().port + '/math-public/';
const errors = [];
const context = await browser.newContext({ viewport: { width: 1366, height: 950 } });
const page = await context.newPage();
page.setDefaultTimeout(7000);
page.on('pageerror', e => errors.push(String(e)));
page.on('requestfailed', req => {
  // Chrome may cancel its background favicon request during a navigation.
  // Every page also loads the same mark as a visible, checked image.
  if (req.resourceType() === 'other' && req.failure().errorText === 'net::ERR_ABORTED' &&
      req.url() === new URL('mark.svg', base).href) return;
  errors.push([req.resourceType(), req.failure().errorText, req.url()]);
});
page.on('response', res => { if (!res.ok()) errors.push([res.status(), res.url()]); });
page.on('request', req => {
  if (req.url().startsWith('http') && !req.url().startsWith(base)) errors.push('Third-party request ' + req.url());
});
const open = async name => {
  await page.goto(new URL(name, base).href);
  await page.evaluate(() => document.fonts.ready);
  if (name.startsWith('reader')) await page.waitForSelector('#source .selected, #reader-error:not([hidden])');
};
const el = s => page.locator(s);
const text = s => el(s).innerText();
const count = s => el(s).count();
const see = (s, str) => text(s).then(value => assert.ok(value.includes(str), s + ': ' + value));
const timeout = () => page.waitForLoadState('load');
async function audit() {
  await page.addScriptTag({ path: require.resolve('axe-core/axe.min.js') });
  const issues = await page.evaluate(async () => {
    const options = { runOnly: { type: 'tag', values: ['wcag2a', 'wcag2aa', 'wcag21a', 'wcag21aa', 'wcag22aa', 'best-practice'] } };
    const r = await globalThis.axe.run(document, options);
    return r.violations.map(v => [v.id, v.nodes.length, v.nodes[0].target, v.nodes[0].failureSummary]);
  });
  if (issues.length) errors.push([page.url(), ...issues]);
}
async function download(selector = '#download') {
  const [file] = await Promise.all([page.waitForEvent('download'), el(selector).click()]);
  return JSON.parse(fs.readFileSync(await file.path(), 'utf8'));
}

async function checkPosters() {
  // Decode the actual download in a separate browser page, using an unrelated
  // decoder. Reopen the QR parameters and compare every exported value.
  const scanner = await context.newPage();
  try {
    await scanner.addScriptTag({ path: require.resolve('jsqr') });
    for (const name of [
      'clique.zh.html?five=1&ring=1', 'clique.html?drop=claw',
      'cube.zh.html?mask=0357&mode=minimum', 'cube.html?mask=0000',
      'cube.zh.html?mask=0357&mode=minimum&view=3d&yaw=162&pitch=38',
      'shores.html?k=3&m=622&p=3&a=933', 'shores.zh.html?k=3&m=621&p=3&a=384',
      'cayley.zh.html?graph=0&edge=8', 'cayley.html?graph=2&edge=7'
    ]) {
      await open(name + '&private=do-not-forward#local-notes');
      const expected = await download();
      const [file] = await Promise.all([page.waitForEvent('download'), el('#poster').click()]);
      const data = fs.readFileSync(await file.path()).toString('base64');
      const decoded = await scanner.evaluate(async payload => {
        const image = new Image();
        image.src = 'data:image/png;base64,' + payload;
        await image.decode();
        const c = document.createElement('canvas');
        c.width = image.width;
        c.height = image.height;
        const ctx = c.getContext('2d');
        ctx.drawImage(image,0,0);
        const pixels = ctx.getImageData(0,0,c.width,c.height).data;
        return [c.width, c.height, globalThis.jsQR(pixels,c.width,c.height)?.data];
      },data);
      assert.deepEqual(decoded,[1600,900,'https://zycxfyh.github.io/math-public/'+name]);
      await open(decoded[2].split('/math-public/')[1]);
      assert.deepEqual(await download(), expected);
    }
  } finally {
    await scanner.close();
  }
  console.log('Nine offline PNGs decoded and reproduced with the same results and no private query fields.');
}

async function inspectLights() {
  await open('lights.zh.html?private=do-not-copy');
  assert.equal(await count('#lamps button'),16);
  assert.equal(await count('.gl-picks a'),18);
  assert.equal(new URL(page.url()).searchParams.has('private'),false);
  await el('#hint').click();
  assert.equal(await el('.suggest').getAttribute('data-lamp'),'6');
  await el('[data-lamp="2"]').focus();
  await page.keyboard.press('ArrowDown');
  await page.keyboard.press('Space');
  assert.equal(await el('#set-b').getAttribute('aria-pressed'),'true');
  for(const i of [1,8,9])await el('[data-lamp="'+i+'"]').click();
  const won=await download();
  assert.ok(won.solved&&won.bonus);
  assert.deepEqual(won.shared,[0]);
  assert.equal(await count('#ray-list button'),2);
  await el('#spin').click();
  const moved=await download();
  assert.ok(moved.bonus&&moved.board!==won.board);
  await el('#undo').click();
  await el('.lang').click();
  await el('html.interactive #lamps').waitFor();
  assert.deepEqual(await download(),won);
  await el('#trap summary').first().click();
  await el('[data-vote="4"]').click();
  assert.equal(await count('#little .auto'),4);
  await open('lights.html?mask=0357&a=0007&b=0000');
  assert.deepEqual((await download()).spill,[3]);
  await open('lights.html?mask=ffff&a=not-a-mask&b=0000');
  assert.ok(await text('#gl-status'));
  await el('.gl-picks a').last().click();
  for(let k=0;k<8;k++) {
    await el('#hint').click();
    await el('.suggest').click();
  }
  const last=await download();
  assert.equal(last.board,'3dda');
  assert.ok(last.bonus&&last.shared.length===2);
  assert.match(await el('#proof-line').getAttribute('href'),/SeventhLight\.lean#L\d+$/);
  await el('#gl-solid').click();
  await el('html.interactive #planes').waitFor();
  assert.equal((await download()).target,0x3dda);
}

async function inspectClockSeries() {
  await open('film.zh.html?s=94&private=ignore-me');
  assert.equal(await el('#play').getAttribute('aria-pressed'),'false');
  assert.equal(new URL(page.url()).searchParams.has('private'),false);
  await page.addScriptTag({path:require.resolve('jsqr')});
  const code=await page.evaluate(()=>{
    const ctx=document.querySelector('#movie').getContext('2d');
    return globalThis.jsQR(ctx.getImageData(1000,210,500,500).data,500,500)?.data;
  });
  assert.equal(code,'https://zycxfyh.github.io/math-public/echo.zh.html?k=7&first=7&pair=22#fold');
  await el('.fm-strip button').nth(4).click();
  assert.equal(await el('#seek').inputValue(),'49');
  await el('#audio').click();
  await el('#play').click();
  await page.waitForFunction(()=>+document.querySelector('#seek').value>49.1);
  await el('#play').click();
  await el('.fm-strip button').nth(5).click();
  assert.ok((await el('#open-example').getAttribute('href')).includes('pair=43'));
  await el('#open-example').click();
  await see('#paired','没有碰到虚线');

  await open('detective.zh.html?n=25&k=7');
  const miss=await download();
  assert.deepEqual(miss.witness.same,['140']);
  await el('#split').click();
  await el('#try-split').click();
  assert.equal(await el('#ask').inputValue(),'5');
  await el('#one').click();
  assert.deepEqual((await download()).steps,[9]);
  await el('#two').click();
  const win=await download();
  assert.deepEqual(win.steps,[5,6]);
  assert.equal(win.witness,null);
  await el('#test-sizes').click();
  assert.deepEqual((await download('#save-sweep')).steps,win.steps);
  await el('#seven').click();
  await see('#hits','10 / 22');
  assert.equal(await count('.bx-dial'),22);
  await page.emulateMedia({reducedMotion:'reduce'});
  await el('#find').click();
  await see('#hits','22 / 22');
  await page.emulateMedia({reducedMotion:'no-preference'});
  const score=await download('#save-sweep');
  assert.deepEqual(score.steps,[17]);
  assert.ok(score.scores.every(row=>row.groups===row.classes));
  await el('#outlast').click();
  await el('#last-tie').click();
  await see('#read-b','4,248,512,840');
  await el('#split').click();
  await see('#read-a','349,526');
  const record=await download('#save-horizon');
  assert.deepEqual(record.splitCounts,['349526','349524']);
  await el('.lang').click();
  assert.deepEqual(await download('#save-horizon'),record);
  await see('#read-b','349,524');
  await el('#cycle button').nth(5).click();
  await see('#pile-2','11');
  await el('#next-slot').click();
  await see('#pile-1','21');
  await open('beyond.html?k=7&l=7&limit=126&at=127&private=ignore-me');
  assert.deepEqual((await download('#save-sweep')).steps,[7]);
  assert.equal(new URL(page.url()).searchParams.has('private'),false);
  const big=await download('#save-horizon');
  assert.equal(big.splitAt,127);
  assert.equal(BigInt(big.splitCounts[0])-BigInt(big.splitCounts[1]),2n);
  await el('#source summary').click();
  await el('#agent summary').click();
  // axe requests styles via XHR, which Chrome blocks between file URLs.
  if (base.startsWith('http')) await audit();
}

async function inspectClocks() {
  await open('echo.zh.html?private=ignore-me');
  await see('#returns-A','440');
  assert.equal(await text('#steps'),'6');
  await el('[data-pick=tie]').click();
  await see('#returns-A','86');
  await see('#returns-B','84');
  await see('#answer','出乎预料');
  assert.equal(new URL(page.url()).searchParams.has('private'),false);
  await el('#next-k').click();
  await see('#returns-A','6,020');
  await see('#returns-B','6,020');
  await el('#claim button[type=submit]').click();
  await see('#verdict','第 14 步');
  await el('#see-witness').click();
  assert.equal(await text('#steps'),'14');
  await see('#margin','−2');
  await el('#bend').click();
  await page.waitForFunction(()=>document.querySelector('#angle').value==='180');
  await el('#fold-second').click();
  assert.equal(await text('#steps'),'7');
  await see('#end-B','回到 0');
  await el('[data-col="1"] [data-side=q]').click();
  await el('#last-pair').click();
  await see('#paired','没有碰到虚线');
  await el('#choose-p').selectOption('-14');
  const saved=await download();
  assert.equal(saved.fold.other,null);
  assert.equal(saved.fold.p,-14);
  assert.equal(saved.observation.a,'86');
  assert.equal(saved.claim.firstFailure,14);
  assert.equal(saved.counterexample.gap,'-2');
  await el('.lang').click();
  assert.deepEqual(await download(),saved);
  await el('#start').selectOption('14');
  await el('#claim-rule').selectOption('B');
  await el('#claim button[type=submit]').click();
  await see('#verdict','True for all');
  assert.equal((await download()).counterexample,null);
  await open('echo.html?k=28&first=9&pair=100000&p=z&q=%3Cscript%3E');
  const high=await download();
  assert.equal(high.observation.words,'72057594037927936');
  assert.equal(high.path.p.length,28);
  assert.equal(high.fold.index,22);
  await open('echo.html?k=0');
  assert.equal((await download()).path.p,'');
  assert.ok(await el('#play-route').isDisabled());
}

async function inspectSolid() {
  await open('cube.zh.html?mask=0357&mode=minimum&view=3d');
  const turn = el('[data-turn="15 0"]'), canvas = el('#solid');
  const bytes = async () => {
    const [saved] = await Promise.all([page.waitForEvent('download'), el('#save-solid').click()]);
    return fs.readFileSync(await saved.path());
  };
  const example = fs.readFileSync(new URL('cube-0357.stl',directory));
  await see('#solid-info','重叠点 0');
  assert.ok((await bytes()).equals(example));
  const image = () => canvas.evaluate(c=>c.toDataURL());
  const original = await image();
  await turn.click();
  await page.waitForFunction(() => new URL(location.href).searchParams.get('yaw') === '162');
  await page.waitForFunction(first => document.getElementById('solid').toDataURL() !== first, original);
  assert.ok((await bytes()).equals(example));
  await el('.lang').click();
  await timeout();
  await see('#solid-info','shared vertex 0');
  assert.equal(new URL(page.url()).searchParams.get('yaw'),'162');
  await el('#home-view').click();
  await page.waitForFunction(first => document.getElementById('solid').toDataURL() === first, original);
  await canvas.scrollIntoViewIfNeeded();
  const bounds = await canvas.boundingBox();
  // At the home pose, the shared corner is just to the right of bottom center.
  await canvas.click({position:{x:bounds.width*.564,y:bounds.height*.856}});
  assert.equal(await el('#mask').inputValue(),'0356');
  const changed = await bytes();
  assert.ok(!example.equals(changed));
  assert.match(changed.toString('ascii',0,80),/mask 0356 /);
  await el('[data-v="0"]').click();
  assert.ok((await bytes()).equals(example));
  await el('#original').click();
  assert.match((await bytes()).toString('ascii',0,80),/overlap 0000/);
  await el('#optimum').click();
  await canvas.scrollIntoViewIfNeeded();
  const b = await canvas.boundingBox();
  await page.mouse.move(b.x+b.width*.5,b.y+b.height*.5);
  await page.mouse.down();
  await page.mouse.move(b.x+b.width*.7,b.y+b.height*.55,{steps:4});
  await page.mouse.up();
  assert.equal(await el('#mask').inputValue(),'0357');
  assert.ok(new URL(page.url()).searchParams.has('yaw'));
  await el('#slices-view').click();
  assert.ok(!await canvas.isVisible());
  assert.equal(await count('.slice button:visible'),16);
  assert.ok(!new URL(page.url()).searchParams.has('view'));
  assert.ok(!new URL(page.url()).searchParams.has('yaw'));
  assert.equal(await el('#mask').inputValue(),'0357');
}

try {
  const pages = ['index', 'cube', 'cayley', 'echo', 'film', 'detective', 'beyond', 'lights', 'shores', 'clique', 'updates', 'experiments', 'overview', 'verification', 'reader',
    ...built.families.map(f => 'r/' + f.id)];
  let checked = 0, scans = 0;
  for (const name of pages) for (const suffix of ['.html', '.zh.html']) {
    await open(name + suffix);
    assert.equal(await el('link[rel=icon]').evaluate(e => e.href), new URL('mark.svg', base).href);
    assert.ok(await page.evaluate(() => [...document.images].some(img =>
      img.src === document.querySelector('link[rel=icon]').href && img.naturalWidth > 0)));
    if (name.startsWith('r/')) {
      assert.equal(await count('.decl'), built.families.find(f => 'r/' + f.id === name).declarations.length);
    }
    for (const width of [320, 390, 768, 1024, 1440]) {
      await page.setViewportSize({ width, height: 900 });
      const measure = await page.evaluate(() => ({
        scroll: document.documentElement.scrollWidth,
        missing: [...document.images].filter(img => !img.complete || !img.naturalWidth).map(img => img.src),
      }));
      if (measure.scroll > width || measure.missing.length) errors.push([name + suffix, width, measure]);
      checked++;
    }
    if (process.env.ATLAS_AUDIT_ALL === '1') {
      for (const width of [320, 1366]) {
        await page.setViewportSize({ width, height: 900 });
        await audit();
        scans++;
      }
    } else if (['index', 'cube', 'cayley', 'echo', 'film', 'detective', 'beyond', 'lights', 'shores', 'clique', 'updates', 'experiments', 'overview', 'verification', 'reader',
      'r/p065-bipartite-profile', 'r/p070-connected-six', 'r/erdos934-abelian'].includes(name)) {
      if (suffix === '.zh.html') await page.setViewportSize({width: 390, height: 844});
      await audit();
      scans++;
      if (['index', 'cube', 'reader'].includes(name)) {
        await page.setViewportSize({width:320, height:800});
        await audit();
        scans++;
      }
    }
  }
  const target = 'lean/p064-exact-cover4/CoverTable.lean';
  for (const suffix of ['.html','.zh.html']) {
    await open('cube'+suffix+'?mask=0357&mode=minimum&view=3d');
    for (const width of [320,390,768,1024,1440]) {
      await page.setViewportSize({width,height:900});
      assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width);
      assert.equal(await count('.slice button:visible'),16);
      checked++;
      if (width === 320 || width === 1440) { await audit(); scans++; }
    }
    await open('reader'+suffix+'?to='+target+'&route=17');
    await el('#path-steps li').first().waitFor();
    for (const width of [320,390,768,1024,1440]) {
      await page.setViewportSize({width,height:900});
      assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width);
      checked++;
      if (width === 320 || width === 1440) { await audit(); scans++; }
    }
  }
  console.log(checked, 'layout checks,', scans, 'accessibility scans. Axe reports and page errors:', errors.length);
  assert.deepEqual(errors.slice(0, 5), []);
  await page.setViewportSize({ width: 1366, height: 900 });
  await inspectSolid();
  await inspectClocks();
  await inspectClockSeries();
  await inspectLights();
  if (built.archive.payload_verified) {
    await open('updates.zh.html');
    const events = await count('.event');
    assert.ok(events && events <= 50);
    const category = (await el('.event').first().getAttribute('data-kinds')).split(' ')[0];
    await el('#kind').selectOption(category);
    const area = await el('#area option').nth(1).getAttribute('value');
    await el('#area').selectOption(area);
    assert.equal(await count('.event:visible'), await count('.event[data-areas~="'+area+'"][data-kinds~="'+category+'"]'));
    await el('.lang').click();
    await timeout();
    assert.equal(await el('#area').inputValue(), area);
    assert.equal(await el('#kind').inputValue(), category);
    await el('#search').fill('zzznosuchcommitzzz');
    assert.ok(await el('#nothing').isVisible());
    await el('#reset').click();
    assert.equal(await count('.event:visible'),events);
    const short = await el('.event code').first().innerText();
    await el('#search').fill(short);
    assert.equal(await count('.event:visible'),1);
    assert.ok((await el('.event:visible h2 a').getAttribute('href')).includes('/commit/'+short));
    assert.equal(await el('.feed .copy').getAttribute('data-name'),'https://zycxfyh.github.io/math-public/updates.atom');
  }
  await open('index.html');
  await page.keyboard.press('/');
  assert.ok(await el('#search').evaluate(i => i === document.activeElement));
  await el('#search').fill('Erdos 934');
  assert.equal(await count('article.item:visible'), 1);
  await el('#subject').selectOption('11');
  assert.ok(await el('#empty').isVisible());
  await el('#clear').click();
  await el('[data-kind="lab"]').click();
  assert.equal(await count('article.item:visible'), built.families.filter(f=>f.lab).length);
  await el('[data-kind="source"]').click();
  assert.equal(await count('article.item:visible'), built.families.filter(f=>!f.documents.length).length);
  assert.equal(await count('article.item:visible a.doclink'),0);
  await el('#reset-all').click();
  await el('#search').fill('ConnectedEdgePartitions.edge_count_mod_compatible');
  assert.equal(await count('.hits a:visible'), 2);
  await el('.hits a:visible').last().click();
  await timeout();
  assert.equal(await count('.decl[open]:target'), 1);
  await el('.lang').click();
  await timeout();
  assert.equal(await count('.decl[open]:target'), 1);
  await el('#search').fill('counterexample_537');
  assert.equal(await count('.decl:visible'), 1);
  await el('#clear').click();
  await el('#group').selectOption('p070-connected-six/threshold537');
  assert.ok(await count('.decl:visible') > 0);
  await el('.citation summary').first().click();
  await see('.citation[open] pre', 'SHA-256');
  await open('index.zh.html?q=' + encodeURIComponent('四维立方体'));
  assert.equal(await count('article.item:visible'), 1);
  const auxiliary = built.families.filter(f => f.contributions.includes('auxiliary formalization')).map(f => f.id).sort();
  for (const id of ['p045-conditional-honeycomb-factors','p112-adaptive-linear-range-parity',
    'pc3531-near-saturated-periodic-rows','pc691-finite-outer-billiard-repeat']) assert.ok(auxiliary.includes(id));
  for (const [file, label] of [['index.html','Auxiliary formalization'],['index.zh.html','辅助形式化']]) {
    await open(file);
    await see('#contributions option[value="auxiliary formalization"]',label);
    await el('#contributions').selectOption('auxiliary formalization');
    assert.deepEqual((await el('article.item:visible').evaluateAll(items=>items.map(item=>item.id))).sort(),auxiliary);
    await el('#reset-all').click();
    assert.equal(await count('article.item:visible'),built.families.length);
  }
  console.log('Catalogue, grouped declarations, language links, filters and citation passed.');

  if (built.archive.payload_verified) {
    const current = built.families.find(f => f.id === 'p065-bipartite-profile');
    const added = current.declarations.filter(d => d.archive_delta === 'added');
    await open('verification.zh.html');
    await el('a[href*="p065-bipartite-profile.zh.html?period=added"]').click();
    await timeout();
    assert.equal(await count('.decl:visible'), added.length);
    assert.equal(await count('.decl[data-delta="same"]:visible'), 0);
    await el('#clear').click();
    assert.equal(await count('.decl:visible'), current.declarations.length);
  }
  await open('r/p064-exact-cover4.html');
  await el('.reading a[href*="reader.html"]').first().click();
  await see('#source .selected code', 'original_needs_four_iff');
  await see('#hash-status', 'SHA-256 matched');
  await el('#lineno').fill('2');
  await el('#jump').click();
  assert.equal(await el('#source .selected').getAttribute('id'), 'L2');
  await el('#names a').first().click();
  await el('#source .selected:target').waitFor();
  await see('#source .selected code', 'cover_semantic_equivalence');
  await el('#deps a').first().click();
  await el('#source .selected').waitFor();
  await see('#filename','ExactCover4.lean');
  await el('#search').fill('ConnectedEdgePartitions.edge_count_mod_compatible');
  assert.equal(await count('#found li'), 2);
  await el('#found li a').last().click();
  await see('#source .selected code','edge_count_mod_compatible');
  await el('#wrap-lines').check();
  assert.equal(await el('#source .selected code').evaluate(n => getComputedStyle(n).whiteSpace), 'pre-wrap');
  await open('reader.html?file=invalid.lean');
  await see('#reader-error', 'absent');
  console.log('Pinned source lines, declaration navigation, module imports, search and invalid file passed.');

  await open('reader.html');
  // Force input in the same task as expansion. A later toggle event must not reset this filter.
  assert.equal(await page.evaluate(() => {
    document.querySelector('#paths').open = true;
    const field = document.querySelector('#path-search');
    field.value = 'CoverTable';
    field.dispatchEvent(new Event('input'));
    return document.querySelectorAll('#path-choices li').length;
  }),1);
  await page.waitForFunction(()=>UI.params.has('to'));
  assert.equal(await el('#path-search').inputValue(),'CoverTable');
  await el('#paths summary').click();
  await page.waitForFunction(()=>!UI.params.has('to'));
  await el('#paths summary').click();
  await el('#path-search').fill('CoverTable');
  await see('#path-result','4 steps · 17 shortest paths');
  await el('#path-next').click();
  await el('#path-prev').click();
  assert.equal(await el('#path-rank').inputValue(),'1');
  await el('#path-rank').fill('18');
  await el('#path-go').click();
  assert.equal(await el('#path-rank').evaluate(input => input.validity.valid),false);
  await el('#path-rank').fill('17');
  await el('#path-rank').press('Enter');
  await el('.lang').click();
  await el('#source .selected').waitFor();
  await see('#path-result','4 步 · 17 条最短路径');
  assert.equal(await el('#path-rank').inputValue(),'17');
  const trail = await download('#path-save');
  assert.equal(trail.revision,built.revision);
  assert.equal(trail.direction,'imports');
  assert.equal(trail.target,target);
  assert.equal(trail.path_number,'17');
  assert.equal(trail.route.length,5);
  await el('#path-steps a.import-line').nth(1).click();
  await see('#source .selected code','import '+trail.route[2].module);
  await open('reader.html?file='+target+'&to='+trail.start);
  assert.equal((await download('#path-save')).direction,'imported_by');
  await el('#path-depth').selectOption('4');
  await el('#path-search').fill('original_needs_four_iff');
  assert.equal(await count('#path-choices li'),1);
  await el('#path-search').fill('unknown-file-333777');
  await see('#path-error','No matching file');
  await el('#path-deps').click();
  await see('#path-result','1 step · one shortest path');
  await el('#paths summary').click();
  await page.waitForFunction(()=>!UI.params.has('to'));
  await open('reader.html?to=missing');
  await see('#path-error','No import path');
  await open('reader.html?to='+target+'&route=999999999999999999');
  await see('#path-error','Unknown path number');
  await el('#path-choices button').first().click();
  await see('#path-result','4 steps');
  const files = JSON.parse(fs.readFileSync(new URL('modules.json',directory),'utf8')).modules;
  const modulePath = name => files.find(m => m.module === name).path;
  const source = modulePath('LovaszElevenFinal'), endpoint = modulePath('LovaszFourNineUnionOrbitData');
  await page.setViewportSize({ width:320, height:800 });
  await open('reader.zh.html?file='+source+'&to='+endpoint);
  await el('#path-more').click();
  assert.equal(await count('#path-choices li'),120);
  const total = (await download('#path-save')).shortest_paths;
  assert.ok(BigInt(total)>1000000n);
  await el('#path-rank').fill(total);
  await el('#path-go').click();
  const last = await download('#path-save');
  assert.equal(last.path_number,total);
  assert.equal(last.route.at(-1).file,endpoint);
  assert.ok(await el('#path-next').isDisabled());
  assert.equal(await el('#path-next').evaluate(b=>b.offsetTop),await el('#path-prev').evaluate(b=>b.offsetTop));
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),320);
  await page.setViewportSize({width:1366,height:900});
  console.log('Shortest paths, import lines, large ranks, reverse lookup, share state and JSON passed.');

  await open('r/p074-claw-seed-bound.html');
  await el('.actions a[href="../clique.html"]').click();
  await see('#verdict','No six-clique');
  assert.equal((await download()).lean_example,'P074.two_triangle_guard_essential');
  await el('#ring').check();
  await el('#five').check();
  const connected=await download();
  assert.equal(connected.lean_example,null);
  assert.equal(connected.checks.components,1);
  assert.equal(connected.checks.order,55);
  assert.equal(connected.edges.length,110);
  await el('.lang').click();
  await see('#graph-facts','110 条边');
  assert.deepEqual(await download(),connected);
  for (const key of ['claw','degree','order','none']) {
    await el('[data-drop="'+key+'"]').click();
    const report=await download();
    assert.deepEqual(report.checks.failures,key==='none'?[]:[key]);
    assert.equal(await count('#witness line'),report.edges.length);
    assert.equal(Boolean(report.checks.clique),key==='none');
  }
  await open('cube.html?mask=FE00');
  await see('#row', 'ProbeBlock.lean#L6');
  await el('[data-mask="0357"]').click();
  await see('#planes', '2 planes');
  await see('#bound', 'v0');
  await see('#savings', '4,080');
  assert.equal(await count('.shared'), 1);
  assert.equal(await count('#histogram li'), 5);
  await see('#histogram [aria-current=true]', '33,399');
  await el('#equations button').last().hover();
  assert.equal(await count('.shared.muted'), 0);
  const case357 = await download();
  assert.equal(case357.planes.length, 3);
  assert.equal(case357.supplemental.planes.length, 2);
  await el('#original').click();
  await see('#planes', '3 planes');
  await el('#another').click();
  assert.equal(await el('#mask').inputValue(), '035B');
  await see('#planes', '2 planes');
  await el('[data-mask="fffe"]').click();
  await see('#planes', '4 planes');
  await el('[data-v="0"]').click();
  await see('#selected', '16 of 16');
  await see('#vertex', ' · selected');
  await el('[data-mask="0000"]').click();
  assert.equal((await download()).planes.length, 0);
  await el('#mask').fill('FE00');
  await el('#audit').click();
  await see('#audit-result', '65,536');
  assert.equal((await download()).target, 65024);
  await el('.lang').click();
  await timeout();
  await see('#row', 'ProbeBlock.lean#L6');

  await open('shores.html');
  await see('#winners', '3, 9, 15, 21');
  await el('[data-case="3,621,3"]').click();
  await see('#winners', '384, 1479');
  await el('[data-case="3,622,3"]').click();
  await see('#winners', '933');
  await el('#shore').press('ArrowLeft');
  assert.equal((await download()).a, 932);
  await el('#k').selectOption('8');
  assert.equal(await el('#m').inputValue(), '48');
  await el('#p').selectOption('8');
  await el('#candidate-list button').first().click();
  const result = await download();
  assert.equal(result.a, result.quota.reduce((a,b) => a+b,0));
  await open('shores.html?k=9&m=123456&p=NaN&a=100000000');
  await see('#winners', '3, 9, 15, 21');

  await open('index.html');
  assert.equal(await page.locator('#hero-graph').count(), 0);
  assert.equal(await page.locator('#hero-lab').count(), 0);
  await page.locator('nav a[href="experiments.html"]').click();
  assert.equal(await page.locator('#hero-graph').count(), 1);
  await el('#next').click();
  await el('#hero-lab').click();
  await timeout();
  await see('#edge-summary', '84');
  await el('#examples button').last().click();
  await el('#edge').press('End');
  assert.equal((await download()).edges.length, 114);
  await see('#geometry', '38 vertices');
  await see('#checked', '6,441');
  assert.deepEqual(errors, []);
  base = directory.href;
  await inspectClocks();
  await inspectClockSeries();
  await inspectLights();
  await inspectSolid();
  await checkPosters();
  await open('clique.zh.html?ring=1&five=1');
  assert.deepEqual(await download(),connected);
  await el('.clique-note a').click();
  await see('#source .selected code','two_triangle_guard_essential');
  await open('reader.zh.html?to='+target+'&route=17');
  await see('#path-copy','复制参数');
  assert.deepEqual(await download('#path-save'),trail);
  await open('index.zh.html');
  await el('#search').fill('934');
  assert.ok(await el('#erdos934-abelian').isVisible());
  await el('.lang').click();
  await timeout();
  assert.equal(await el('#search').inputValue(), '934');
  await open('cube.html');
  await el('#mask').fill('FE00');
  await see('#share', 'Copy parameters');
  assert.equal(await page.evaluate(() => UI.share()), 'cube.html?mask=FE00');
  await el('.lang').click();
  await timeout();
  await see('#row', 'ProbeBlock.lean#L6');
  assert.equal((await download()).target, 65024);
  await el('#local-row').click();
  await el('#source .selected').waitFor();
  await see('#filename','ProbeBlock.lean');
  assert.equal(await el('#source .selected').getAttribute('id'), 'L6');
  assert.ok(await el('#wrap-lines').isVisible());
  await see('#hash-status','SHA-256');
  await open('cube.zh.html');
  await el('a[href*="to=lean/p064-exact-cover4/CoverTable.lean"]').click();
  await el('#source .selected').waitFor();
  await see('#path-result','4 步 · 17 条最短路径');
  await see('#source .selected code','original_needs_four_iff');
  await open('shores.zh.html?k=3&m=622&p=3');
  await see('#winners', '933');
  await open('cayley.html?graph=2');
  await see('#geometry', '38 vertices');
  assert.deepEqual(errors, []);
  const plain = await browser.newPage({ javaScriptEnabled: false });
  if (built.archive.payload_verified) {
    await plain.goto(new URL('updates.zh.html',base).href);
    assert.ok(await plain.locator('article.event:visible').count());
    assert.equal(await plain.locator('.search:visible').count(), 0);
  }
  await plain.goto(new URL('index.html',base).href);
  assert.equal(await plain.locator('article.item:visible').count(), built.families.length);
  assert.equal(await plain.locator('.search:visible').count(), 0);
  await plain.locator('#p064-exact-cover4 h4 a').click();
  await plain.locator('.decl summary').first().click();
  assert.ok(await plain.locator('.decl[open] pre').isVisible());
  console.log('Interactive calculations, exported files and no-script reading paths passed.');
} finally {
  await browser.close();
  server.close();
}
