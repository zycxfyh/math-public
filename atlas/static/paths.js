// The graph contains only explicit in-repository imports. Each file has its own identity.
(() => {
  'use strict';
  function index(modules) {
    const incoming = modules.map(() => []);
    const outgoing = modules.map((m, i) => {
      if (m.import_lines.length !== m.imports.length || new Set(m.imports).size !== m.imports.length)
        throw new Error('Inconsistent import list');
      for (const [j, k] of m.imports.entries()) {
        const line = m.import_lines[j];
        if (!Number.isInteger(k) || !modules[k] || !Number.isInteger(line) || line < 1 || line > m.lines)
          throw new Error('Invalid import location');
        incoming[k].push(i);
      }
      return m.imports;
    });
    return { modules, incoming, outgoing };
  }

  function explore(graph, start, reverse = false) {
    const edges = reverse ? graph.incoming : graph.outgoing;
    const parents = reverse ? graph.outgoing : graph.incoming;
    if (!edges[start]) throw new Error('Unknown module');
    const queue = [start], depth = new Map([[start,0]]), count = new Map([[start,1n]]);
    const levels = [];
    // All predecessors at distance d are processed before anything at d+1.
    // Store exact counts, never an exponentially large list of paths.
    for (let cursor = 0; cursor < queue.length; cursor++) {
      const i = queue[cursor], d = depth.get(i) + 1;
      for (const j of edges[i]) {
        if (!depth.has(j)) {
          queue.push(j);
          depth.set(j,d);
          count.set(j,0n);
          levels[d-1] = (levels[d-1] || 0) + 1;
        }
        if (depth.get(j) === d) count.set(j, count.get(j) + count.get(i));
      }
    }
    const targets = queue.slice(1);
    // Select a single shortest route by its one-based number. Each eligible predecessor
    // contributes one consecutive block. Output always follows the source import direction.
    function route(goal, number = 1n) {
      if (!depth.has(goal) || goal === start) throw new Error('No import path');
      if (typeof number !== 'bigint' || number < 1n || number > count.get(goal))
        throw new RangeError('Path number out of range');
      const path = [goal];
      let at = goal;
      while (at !== start) {
        const next = parents[at].find(p => {
          if (depth.get(p) !== depth.get(at) - 1) return false;
          if (number <= count.get(p)) return true;
          number -= count.get(p);
          return false;
        });
        if (next === undefined) throw new Error('Inconsistent graph');
        at = next;
        path.push(at);
      }
      return reverse ? path : path.reverse();
    }
    return { start, reverse, targets, levels, depth, count, route };
  }

  function describe(graph, search, goal, number, revision) {
    const { modules } = graph;
    const ids = search.route(goal, number);
    const route = ids.map((id, i) => {
      const m = modules[id];
      const next = ids[i+1];
      const source = { group: m.group, module: m.module, file: m.path, sha256: m.sha256 };
      if (next !== undefined) {
        source.import_line = m.import_lines[m.imports.indexOf(next)];
        source.imports = modules[next].module;
      }
      return source;
    });
    return { schema: 1, relation: 'local_module_import', revision,
      start: modules[search.start].path, target: modules[goal].path,
      direction: search.reverse ? 'imported_by' : 'imports',
      distance: ids.length - 1, shortest_paths: search.count.get(goal).toString(),
      path_number: number.toString(), route };
  }
  globalThis.ImportPaths = { index, explore, describe };
})();
