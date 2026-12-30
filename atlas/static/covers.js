// Supplemental finite calculation, independent of the Lean proof of the extremal case.
// See atlas/COVERS.md for the span argument, inclusion-exclusion and an independent audit.
(() => {
  'use strict';
  const N = 1 << 16;
  const assert = (test, message) => { if (!test) throw new Error(message); };
  const points = Array.from({ length: 16 }, (_, i) => [1, i & 1, i >> 1 & 1, i >> 2 & 1, i >> 3]);

  // Lift v to (1,v). A real hyperplane trace has a basis of at most four such rows.
  // Test membership in its span by fraction-free elimination. Starting with 0/1,
  // a step takes an absolute bound B to at most 2B², hence at most 32768 here.
  function reduce(v, basis) {
    const row = v.slice();
    for (const [p, b] of basis) {
      if (!row[p]) continue;
      const a = row[p];
      for (let j = 0; j < 5; j++) row[j] = b[p] * row[j] - a * b[j];
    }
    return row;
  }
  function closures() {
    const all = new Set();
    function visit(basis, start) {
      let mask = 0;
      for (let v = 0; v < 16; v++) {
        const row = reduce(points[v], basis), p = row.findIndex(x => x !== 0);
        if (p < 0) mask |= 1 << v;
        else if (basis.length < 4 && v >= start) visit([...basis, [p, row]], v + 1);
      }
      if (mask) all.add(mask);
    }
    visit([], 0);
    return all;
  }

  // Subset zeta transform (sign +1) and Möbius inversion (sign -1).
  function transform(a, sign) {
    for (let bit = 1; bit < N; bit *= 2) {
      for (let left = 0; left < N; left += 2 * bit) {
        for (let i = left; i < left + bit; i++) a[i + bit] += sign * a[i];
      }
    }
  }
  function choose(n, k) {
    if (k > n) return 0;
    let result = 1;
    for (let j = 1; j <= k; j++) result = result * (n - j + 1) / j;
    return result;
  }

  function census(planes) {
    const patterns = closures();
    const masks = planes.map(c => {
      assert(c.length === 5 && c.every(x => Number.isInteger(x) && Math.abs(x) <= 32)
        && c.slice(0, 4).some(Boolean), 'Invalid plane in trace census');
      let mask = 0;
      points.forEach(([, a,b,d,e], i) => {
        if (a*c[0] + b*c[1] + d*c[2] + e*c[3] === c[4]) mask |= 1 << i;
      });
      assert(patterns.delete(mask), 'Duplicate or impossible trace');
      return mask;
    });
    assert(!patterns.size, 'Missing affine closures');

    const below = new Float64Array(N), minimum = new Uint8Array(N), ways = new Float64Array(N);
    const histogram = [1,0,0,0,0];
    ways[0] = 1;
    for (const mask of masks) below[mask] = 1;
    transform(below, 1);
    // C(below[S], k) counts unordered k-tuples of distinct traces inside S.
    // Inversion retains exactly the families whose union equals S. C(536,4) < 2^32.
    for (let k = 1; k <= 4; k++) {
      const counts = below.map(n => choose(n, k));
      transform(counts, -1);
      for (let s = 1; s < N; s++) {
        assert(Number.isSafeInteger(counts[s]) && counts[s] >= 0, 'Invalid union count');
        if (!minimum[s] && counts[s]) {
          minimum[s] = k;
          ways[s] = counts[s];
          histogram[k]++;
        }
      }
    }
    assert(histogram.reduce((a,b) => a+b, 0) === N, 'Missing target');

    // Enumerate pairs separately. A disjoint pair rules out a strict improvement.
    const left = new Uint16Array(N), right = new Uint16Array(N);
    const disjoint = new Uint32Array(N), pairs = new Uint32Array(N);
    for (let i = 0; i < masks.length; i++) for (let j = 0; j < i; j++) {
      const s = masks[i] | masks[j];
      if (minimum[s] !== 2) continue;
      if (!pairs[s] || !(masks[i] & masks[j])) { left[s] = j; right[s] = i; }
      pairs[s]++;
      if (!(masks[i] & masks[j])) disjoint[s]++;
    }
    const examples = [];
    for (let s = 1; s < N; s++) if (minimum[s] === 2) {
      assert(pairs[s] === ways[s], 'Trace pair enumeration and inversion disagree');
      if (!disjoint[s]) examples.push(s);
    }
    function compare(row) {
      const s = row.target, k = minimum[s], count = row.planes.length;
      const shorter = k === 2 && !disjoint[s];
      assert(count === k + Number(shorter), 'Unexpected certificate size for target ' + s);
      const best = shorter ? [left[s],right[s]].map(id => (
        { id, coefficients: planes[id], mask: masks[id] }
      )) : row.planes;
      assert(best.reduce((union, p) => union | p.mask, 0) === s, 'Wrong optimal union');
      return { minimum: k, optimalTraceFamilies: ways[s], planes: best,
        intersection: shorter ? best[0].mask & best[1].mask : 0 };
    }
    return { compare, histogram, examples };
  }
  globalThis.CoverCensus = { census, closures };
})();
