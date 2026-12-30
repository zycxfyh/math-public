// Run with node --test atlas/tests/math.test.mjs after python -m atlas build.
import test from 'node:test';
import assert from 'node:assert/strict';
import '../../_site/math.js';
import '../../_site/cube-data.js';
import '../../_site/covers.js';
import fs from 'node:fs';

const { cube, shores, cayley } = globalThis.MathAtlas;
const { CubeTable } = globalThis;
const range = n => Array.from({length: n}, (_, i) => i);

test('every original certificate equals the actual Lean row and its union on all sixteen vertices', () => {
  const witness = cube(CubeTable);
  const sources = new Map();
  let four = 0;
  for (let i = 0; i < 65536; i++) {
    const {planes, file, line, extremal} = witness(i);
    if (!sources.has(file)) {
      const url = new URL('../../lean/p064-exact-cover4/' + file, import.meta.url);
      sources.set(file, fs.readFileSync(url, 'utf8').split(/\r?\n/));
    }
    const lean = sources.get(file)[line-1].match(/\[[\d,]*\]/)[0];
    assert.deepEqual(planes.map(p => p.id), JSON.parse(lean));
    const union = range(16).reduce((mask, v) => {
      const hit = planes.some(({coefficients: [a,b,c,d,r]}) =>
        (v&1 ? a : 0) + (v&2 ? b : 0) + (v&4 ? c : 0) + (v&8 ? d : 0) === r);
      return hit ? mask + 2 ** v : mask;
    }, 0);
    assert.equal(union, i);
    assert.equal(extremal, planes.length === 4);
    if (extremal) four++;
  }
  assert.equal(four, 16);
  assert.equal(sources.size, 17);
});

test('all 65,536 minima and optimal trace counts agree with the independent Python audit', () => {
  const read = cube(CubeTable);
  const {compare, histogram, examples} = CoverCensus.census(CubeTable.planes);
  const file = new URL('../../_site/cube-minima.csv', import.meta.url);
  const rows = fs.readFileSync(file, 'utf8').trim().split(/\r?\n/).slice(1);
  assert.equal(rows.length, 65536);
  assert.deepEqual(histogram, [1,536,33399,31584,16]);
  assert.equal(examples.length, 4080);
  for (const [s, line] of rows.entries()) {
    const [mask, optimal, count, disjoint] = line.split(',').map(Number);
    const w = read(s), best = compare(w);
    assert.equal(mask, s);
    assert.equal(w.planes.length, disjoint);
    assert.equal(best.minimum, optimal);
    assert.equal(best.optimalTraceFamilies, count);
    assert.equal(best.planes.length, optimal);
    assert.equal(best.planes.reduce((sum,p) => sum | p.mask, 0), s);
    assert.equal(!!best.intersection, disjoint > optimal);
  }
  const simple = compare(read(0x0357));
  assert.equal(simple.intersection, 1);
  assert.equal(simple.optimalTraceFamilies, 1);
  assert.equal(compare(read(0xfffe)).optimalTraceFamilies, 808195);
  assert.throws(() => CoverCensus.census(CubeTable.planes.slice(1)), /Missing affine closures/);
  assert.throws(() => CoverCensus.census([...CubeTable.planes, CubeTable.planes[0]]), /Duplicate/);
  assert.throws(() => compare({...read(0x0357), planes: simple.planes}), /Unexpected certificate size/);
});

test('a damaged witness, a zero normal and malformed inputs stop calculation', () => {
  const bad = structuredClone(CubeTable);
  const bytes = Buffer.from(bad.first, 'base64');
  bytes.writeUInt16LE(999, 2);
  bad.first = bytes.toString('base64');
  const read = cube(bad);
  for (const i of [1, -1, 0.5, 65536, NaN]) assert.throws(() => read(i));
  bad.planes[0] = [0,0,0,0,1];
  assert.throws(() => cube(bad));
  assert.throws(() => shores(3, 2, 1.5));
  assert.throws(() => shores(3, 5000000, 3));
  assert.throws(() => shores(2, 6, 1));
});

test('the four graphs have the published edge counts, diameter and distinguishing invariants', () => {
  for (const i of range(4)) {
    const g = cayley(i);
    assert.equal(g.edges.length, i < 2 ? 42 : 114);
    assert.equal(g.diameter, 3);
    assert.equal(g.bipartite, i === 2);
    if (i < 2) assert.equal(g.walks, [86,84][i]);
    for (const [x, row] of g.matrix.entries()) {
      assert.equal(row[x], 0);
      for (const [y, d] of row.entries()) {
        assert.equal(d, g.matrix[y][x]);
        assert.equal(d === 1, x !== y && g.edges[x].some(v => g.edges[y].includes(v)));
      }
    }
  }
});

test('direct enumeration agrees with the score and tie counts on small instances', () => {
  for (const k of [3,4,5]) for (const m of [2,3,5,6]) for (const p of [1,2,3,7]) {
    const { score, counts } = shores(k, m, p);
    const best = score.map(() => null), ways = score.map(() => 0n);
    function visit(n, a, value) {
      if (!n) {
        if (best[a] === null || best[a] > value) { best[a] = value; ways[a] = 1n; }
        else if (best[a] === value) ways[a]++;
        return;
      }
      for (let x = 0; x <= m; x++) visit(n-1, a+x, value + (BigInt(x)*BigInt(m-x))**BigInt(p));
    }
    visit(k, 0, 0n);
    assert.deepEqual(score, best);
    assert.deepEqual(counts, ways);
  }
});

test('candidate reduction preserves every maximizer throughout the supported range', () => {
  let cases = 0;
  for (let k=3; k<=8; k++) for (let m=2; m<=48; m++) for (let p=1; p<=8; p++) {
    const {score, counts, quotas, cost, points, winners} = shores(k, m, p);
    assert.deepEqual(score, score.slice().reverse());
    assert.deepEqual(counts, counts.slice().reverse());
    assert.ok(points.size <= k);
    for (const a of winners) {
      const q = quotas(a);
      assert.equal(q.reduce((s,x) => s+x,0), a);
      assert.equal(q.reduce((s,x) => s+cost[x],0n), score[a]);
      assert.equal(points.get(Math.min(a, k*m-a)), score[a]);
    }
    cases++;
  }
  assert.equal(cases, 2256);
  assert.deepEqual(shores(4,6,1).winners, [3,9,15,21]);
  assert.deepEqual(shores(3,621,3).winners, [384,1479]);
  assert.deepEqual(shores(3,622,3).winners, [933]);
});
