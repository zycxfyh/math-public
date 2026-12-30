// Two clocks. Pure integer computations. No DOM, network, or model required.
(() => {
  "use strict";
  const MAX = 28;
  const kinds = ["all", "odd", "even"];
  const relations = ["A", "B", "tie", "notB", "notA"];
  const mod = (x, n) => ((x % n) + n) % n;
  function requireThat(ok, message) {
    if (!ok) throw new RangeError(message);
  }
  function validStep(k) {
    requireThat(Number.isInteger(k) && k >= 0 && k <= MAX, "steps outside 0..28");
  }
  // d[v] counts all words reaching v. Repetition, reversal and rotation
  // count separately whenever the resulting words differ.
  function count(step) {
    const rows = [Array.from({length: 21}, (_, v) => BigInt(v === 0))];
    while (rows.length <= MAX) {
      const d = rows.at(-1);
      rows.push(d.map((_, v) => d[(v + 1) % 21] + d[mod(v - 1, 21)] +
        d[(v + step) % 21] + d[mod(v - step, 21)]));
    }
    return rows;
  }
  const A = count(6), B = count(8);
  const winner = (a, b) => a === b ? "tie" : a > b ? "A" : "B";
  function inspect(k) {
    validStep(k);
    // A second calculation, using two independent sign strings.
    let bins = [1n], q = [1n, 0n, 0n];
    for (let i = 0; i < k; ++i) {
      bins = [0n, ...bins].map((value, j) => value + (bins[j] ?? 0n));
      q = [q[1] + q[2], q[0] + q[2], q[0] + q[1]];
    }
    const groups = [];
    let a = 0n, b = 0n;
    for (let j = 0; j <= k; ++j) {
      const p = 2 * j - k;
      if (p % 7) continue;
      const copies = bins[j], target = mod(-p, 3);
      const left = copies * q[target], right = copies * q[0];
      groups.push({p, copies, target, left, right, gap: left - right});
      a += left;
      b += right;
    }
    requireThat(a === A[k][0] && b === B[k][0], "inconsistent counts");
    return {steps: k, words: 4n ** BigInt(k), a, b, gap: a-b, result: winner(a,b), q, groups};
  }
  const counts = Array.from({length: MAX+1}, (_, k) => inspect(k));
  function tapes(k) {
    validStep(k);
    // Pick a return to inspect when one exists, with a long final jump.
    const p = counts[k].groups.find(g => g.p > 0 && g.gap !== 0n)?.p ??
      (k % 2 === 0 ? 0 : k);
    const word = x => "+".repeat((k+x)/2) + "-".repeat((k-x)/2);
    let q = k;
    while (q > -k && mod(q + (k % 2 ? p : 0), 3) !== 0) q -= 2;
    return {p: word(p), q: word(q)};
  }
  function route(p, q) {
    requireThat(typeof p === "string" && typeof q === "string" && p.length === q.length &&
      p.length <= MAX && !/[^+-]/.test(p + q), "two equal-length sign strings required");
    const a = [0], b = [0], da = [], db = [];
    let x = 0, y = 0;
    for (let i = 0; i < p.length; ++i) {
      const r = p[i] === "+" ? 1 : -1, s = q[i] === "+" ? 1 : -1;
      x += r;
      y += s;
      da.push((-5*r + 7*s)/2);
      db.push((9*r - 7*s)/2);
      a.push(mod(a[i] + da[i], 21));
      b.push(mod(b[i] + db[i], 21));
    }
    return {p, q, x, y, a, b, da, db};
  }
  function holds(relation, result) {
    return relation === result || relation === "notA" && result !== "A" ||
      relation === "notB" && result !== "B";
  }
  // For each parity the result changes at most once (TwoClocks.comparison).
  // Test the first eligible integer in each nonempty region of that parity.
  function challenge(start, kind, relation) {
    validStep(start);
    requireThat(start < MAX && kinds.includes(kind) && relations.includes(relation), "invalid claim");
    const points = new Set();
    for (const [parity, cut, name] of [[0,14,"even"], [1,7,"odd"]]) {
      if (kind !== "all" && name !== kind) continue;
      const first = start + mod(parity-start, 2);
      points.add(first);
      points.add(Math.max(first, cut));
    }
    const checkpoints = [...points].sort((a,b) => a-b);
    const firstFailure = checkpoints.find(k => !holds(relation, counts[k].result)) ?? null;
    return {start, kind, relation, checkpoints, firstFailure};
  }
  function receipt(k, p, q, claim, mirror) {
    validStep(k);
    const path = route(p, q);
    requireThat(path.p.length === k, "wrong tape length");
    const checked = challenge(claim.start, claim.kind, claim.relation);
    return {
      schema: "two-clocks/v1",
      observation: counts[k],
      path,
      fold: fold(Math.abs(mirror.first), Math.sign(mirror.first), mirror.pair),
      claim: checked,
      counterexample: checked.firstFailure === null ? null : counts[checked.firstFailure],
      scope: "TwoClocks.comparison"
    };
  }
  // For |P|=k=7 or 14 the first row is constant. Index the winning
  // second rows in a fixed sign order, with the survivor last.
  const lists = new Map();
  function fold(k, dir, index) {
    requireThat([7,14].includes(k) && [1,-1].includes(dir), "choose a first crossing");
    const size = k === 7 ? 43 : 5462;
    requireThat(Number.isInteger(index) && index >= 1 && index <= size, "no such walk");
    const p = dir*k;
    const wall = mod(p,3);
    const target = k===7 ? mod(-p,3) : 0;
    const key = p;
    if (!lists.has(key)) {
      const rows = [];
      let survivor = "";
      for (let bits=0;bits<2**k;bits++) {
        let word="", h=0, hit=false;
        for (let j=k-1;j>=0;--j) {
          const next=(bits >> j & 1) ? -dir : dir;
          word+=next===1?"+":"-";
          h+=next;
          if (mod(h,3)===wall) hit=true;
        }
        if (mod(h,3)!==target) continue;
        if (hit) rows.push(word);
        else {
          requireThat(!survivor,"two survivors");
          survivor=word;
        }
      }
      requireThat(rows.length===size-1 && survivor,"incomplete pairing");
      lists.set(key, [...rows,survivor]);
    }
    const q=lists.get(key)[index-1];
    const heights=[0];
    for (const c of q) heights.push(heights.at(-1)+(c==="+"?1:-1));
    const hit=heights.findIndex(y=>mod(y,3)===wall);
    const other=hit===-1 ? null : q.slice(0,hit)+q.slice(hit).replace(/./g,c=>c==="+"?"-":"+");
    return {k, dir, index, size, p, q, heights, wall, hit, other};
  }
  globalThis.TwoClocks = { fold, MAX, kinds, relations, counts, tapes, route, challenge, receipt, mod };
})();
