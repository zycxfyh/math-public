import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import '../../_site/paths.js';

const { modules, revision } = JSON.parse(fs.readFileSync(new URL('../../_site/modules.json', import.meta.url)));
const { index, explore, describe } = globalThis.ImportPaths;
const graph = index(modules);
const byPath = name => modules.findIndex(m => m.path === 'lean/p064-exact-cover4/' + name + '.lean');

test('both directions agree with a separate DAG recurrence for every ordered pair', t => {
  const cache = new Map();
  // Compute results bottom-up in the acyclic import graph, independent of browser BFS.
  function suffixes(start) {
    if (cache.has(start)) return cache.get(start);
    const result = new Map([[start,[0,1n]]]);
    for (const child of modules[start].imports) {
      for (const [goal, [n, ways]] of suffixes(child)) {
        const previous = result.get(goal);
        if (!previous || previous[0] > n+1) result.set(goal,[n+1,ways]);
        else if (previous[0] === n+1) previous[1] += ways;
      }
    }
    cache.set(start,result);
    return result;
  }
  const sizes = [0,0];
  let longest = 0, max = 0n;
  for (const side of [0,1]) {
    for (let root=0; root<modules.length; root++) {
      const search = explore(graph,root,!!side);
      const n = search.targets.length;
      assert.equal(n,search.levels.reduce((a,b)=>a+b,0));
      if (!side) assert.equal(n+1,suffixes(root).size);
      sizes[side] += n;
      for (const goal of search.targets) {
        const [d,ways] = side ? suffixes(goal).get(root) : suffixes(root).get(goal);
        assert.equal(search.depth.get(goal),d);
        assert.equal(search.count.get(goal),ways);
        longest = Math.max(longest,d);
        if (ways > max) max = ways;
      }
      if (!n) continue;
      const end = search.targets.reduce((a,b) => search.count.get(a)>search.count.get(b) ? a : b);
      const last = search.count.get(end);
      for (const rank of new Set([1n,last])) {
        const p = search.route(end,rank);
        assert.equal(p.length,search.depth.get(end)+1);
        assert.equal(p[0],side ? end : root);
        assert.equal(p.at(-1),side ? root : end);
        for (let j=1;j<p.length;j++) assert.ok(modules[p[j-1]].imports.includes(p[j]));
      }
    }
  }
  assert.equal(sizes[0],sizes[1]);
  t.diagnostic(sizes[0]+' reachable ordered pairs, longest minimum '+longest+', most shortest paths '+max);
});

test('all choices from the four-cube theorem to its table open the correct Lean lines', () => {
  const i = byPath('OriginalCover4'), j = byPath('CoverTable');
  const forward = explore(graph,i), backward = explore(graph,j,true);
  assert.equal(forward.depth.get(j),4);
  assert.equal(forward.count.get(j),17n);
  const collect = (search,goal) => {
    const found = new Set();
    for (let n=1n;n<=search.count.get(goal);n++) {
      const report = describe(graph, search, goal, n, revision);
      assert.equal(report.shortest_paths,'17');
      assert.equal(report.path_number,String(n));
      const route = report.route;
      found.add(route.map(x=>x.file).join('/'));
      for (const [k,m] of route.slice(0,-1).entries()) {
        const source = fs.readFileSync(new URL('../../'+m.file,import.meta.url),'utf8').split(/\r?\n/);
        assert.equal(source[m.import_line-1].trim(),'import '+route[k+1].module);
        assert.equal(m.imports,route[k+1].module);
      }
    }
    assert.equal(found.size,17);
    return found;
  };
  assert.deepEqual(collect(forward,j),collect(backward,i));
  for (const rank of [0n, 18n, 1, NaN]) assert.throws(() => forward.route(j,rank),RangeError);
  assert.throws(() => forward.route(i),/No import path/);
  assert.throws(() => forward.route(-1),/No import path/);
  assert.throws(() => index([{ imports:[2], import_lines:[1], lines:1 }]),/Invalid import/);
});

test('path selection stays exact when the path number exceeds safe JS integers', () => {
  const fake = [];
  function add(imports) {
    fake.push({imports,lines:2,import_lines:imports.map((_,i)=>i+1)});
    return fake.length-1;
  }
  const goal = add([]);
  let next = [goal];
  for (let n=0;n<70;n++) next=[add(next),add(next)];
  const start = add(next);
  const routes = explore(index(fake),start);
  assert.equal(routes.count.get(goal),2n**70n);
  assert.equal(routes.depth.get(goal),71);
  const last = 2n**70n;
  assert.notDeepEqual(routes.route(goal,last),routes.route(goal,last-1n));
  assert.notDeepEqual(routes.route(goal,1n),routes.route(goal,last));
});
