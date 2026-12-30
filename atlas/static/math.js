// Finite calculations for the reader. These do not run Lean.
(() => {
  "use strict";
  const range = n => Array.from({ length: n }, (_, i) => i);
  function requireThat(ok, message) {
    if (!ok) throw new Error(message);
  }

  // Read CoverTable.lean and the range certificates packaged by atlas/cube.py.
  function cube(data) {
    const bytes = atob(data.first);
    requireThat(bytes.length === 2 * 65536 && data.planes.length === 536, "Incomplete table");
    const vertices = range(16);
    const masks = data.planes.map(c => {
      requireThat(c.length === 5 && c.every(Number.isSafeInteger) && c.slice(0, 4).some(Boolean),
        "Invalid normal vector");
      let mask = 0;
      for (const v of vertices) {
        let value = 0;
        for (let i = 0; i < 4; i++) value += c[i] * ((v >> i) & 1);
        if (value === c[4]) mask |= 1 << v;
      }
      return mask;
    });
    requireThat(new Set(masks).size === 536, "Inconsistent intersection patterns");
    return function witness(target) {
      requireThat(Number.isInteger(target) && target >= 0 && target <= 65535, "Invalid vertex mask");
      let rest = target;
      const planes = [];
      const missing = 65535 ^ target;
      const extremal = missing !== 0 && (missing & (missing - 1)) === 0;
      while (rest) {
        const id = bytes.charCodeAt(2 * rest) + 256 * bytes.charCodeAt(2 * rest + 1);
        const mask = masks[id];
        requireThat(mask && (rest & mask) === mask && planes.length < (extremal ? 4 : 3),
          "Invalid disjoint cover for " + target);
        planes.push({ id, mask, coefficients: data.planes[id] });
        rest ^= mask;
      }
      requireThat(!extremal || planes.length === 4, "Missing vertex requires four planes");
      const [file, start] = data.starts[target >> 8];
      return { target, extremal, planes, file: file + ".lean", line: start + (target & 255) };
    };
  }

  // Two inequivalent maximizers at each of the degree bounds in Erdős #934.
  const examples = [
    [21, [1, 6]], [21, [1, 8]], [38, [1, 7, 11]], [38, [1, 8, 12]],
  ];
  function distances(adj, root) {
    const queue = [root], dist = adj.map(() => -1);
    dist[root] = 0;
    for (const v of queue) {
      for (const w of adj[v]) {
        if (dist[w] >= 0) continue;
        dist[w] = dist[v] + 1;
        queue.push(w);
      }
    }
    requireThat(queue.length === adj.length, "Disconnected example");
    return dist;
  }
  function cayley(index) {
    const [order, steps] = examples[index];
    const adj = range(order).map(() => []), edges = [];
    for (const step of steps) {
      for (const v of range(order)) {
        const w = (v + step) % order;
        edges.push([v, w]);
        adj[v].push(w);
        adj[w].push(v);
      }
    }
    const adjacent = edges.map(([v, w], i) =>
      edges.flatMap((e, j) => i !== j && (e.includes(v) || e.includes(w)) ? [j] : []));
    const matrix = adjacent.map((_, i) => distances(adjacent, i));
    const diameter = Math.max(...matrix.map(d => Math.max(...d)));
    const parity = distances(adj, 0).map(d => d % 2);
    const bipartite = edges.every(([v, w]) => parity[v] !== parity[w]);
    let walks = adj.map((_, i) => Number(i === 0));
    for (let k = 0; k < 7; k++) walks = adj.map(ns => ns.reduce((v, i) => v + walks[i], 0));
    return { order, steps, edges, matrix, diameter, bipartite, walks: walks[0] };
  }

  // ProfileRowMinimum.lean: one exceptional quota z, followed by a rounded split.
  // At b = m only, L_s(m) is an endpoint sentinel equal to L_s(m-1).
  function low(cost, s, b) {
    const m = cost.length - 1, t = s - 1;
    b = Math.min(b, m - 1);
    let best = null;
    for (let z = 0; z <= b && 2 * z <= m; z++) {
      const d = Math.floor((b - z) / t), e = (b - z) % t;
      if (2 * (d + Number(e > 0)) > m) continue;
      const value = cost[z] + BigInt(t - e) * cost[d] + BigInt(e) * cost[d + 1];
      if (best === null || value < best) best = value;
    }
    requireThat(best !== null, "No admissible residual row");
    return best;
  }

  function candidates(k, cost) {
    const m = cost.length - 1, h = Math.floor(m / 2);
    const half = Math.floor(k / 2), points = new Map();
    for (let r = 0; r < half; r++) {
      const left = b => low(cost, k - r, b);
      const right = b => r ? low(cost, r + 1, m - b) : cost[b];
      let lo = r ? 0 : h, hi = m;
      while (hi - lo > 1) {
        const mid = Math.floor((lo + hi) / 2);
        if (left(mid) <= right(mid)) lo = mid;
        else hi = mid;
      }
      requireThat(left(lo) <= right(lo) && left(hi) > right(hi), "Invalid crossing");
      points.set(r * m + lo, left(lo));
      points.set(r * m + hi, right(hi));
    }
    if (k % 2) points.set(half * m + h, low(cost, half + 1, h));
    return points;
  }

  function shores(k, m, p) {
    requireThat([k, m, p].every(Number.isInteger) && k >= 3 && k <= 8 && m >= 2 &&
      (m <= 48 || (k === 3 && p === 3 && (m === 621 || m === 622))) && p >= 1 && p <= 8,
      "Parameters outside the interactive range");
    const cost = range(m + 1).map(x => BigInt(x * (m - x)) ** BigInt(p));
    const points = candidates(k, cost);
    // Independent min-plus dynamic program over ALL labelled quota vectors.
    let score = [0n], counts = [1n];
    const choices = [];
    for (let i = 1; i <= k; i++) {
      const next = Array(i * m + 1).fill(null), ways = next.map(() => 0n);
      const take = new Uint16Array(next.length);
      for (let a = 0; a < score.length; a++) {
        for (let x = 0; x <= m; x++) {
          const proposal = score[a] + cost[x], b = a + x;
          if (next[b] === null || proposal < next[b]) {
            next[b] = proposal;
            ways[b] = counts[a];
            take[b] = x;
          } else if (proposal === next[b]) {
            ways[b] += counts[a];
          }
        }
      }
      score = next;
      counts = ways;
      choices.push(take);
    }
    function quotas(a) {
      requireThat(Number.isInteger(a) && a >= 0 && a <= k * m, "Invalid shore");
      return choices.slice().reverse().map(take => {
        const x = take[a];
        a -= x;
        return x;
      });
    }
    const maximum = score.reduce((a, b) => a > b ? a : b);
    const winners = score.flatMap((v, a) => v === maximum ? [a] : []);
    requireThat(points.size <= k && [...points].every(([a, value]) => score[a] === value)
      && winners.every(a => points.has(Math.min(a, k * m - a))), "Candidate and DP results disagree");
    return { k, m, p, cost, score, counts, quotas, points, maximum, winners };
  }

  globalThis.MathAtlas = { cube, cayley, shores, examples };
})();
