// Finite simple graphs in the hypothesis experiment. Vertex numbers start at zero.
(() => {
  'use strict';
  function generate(drop, five = false, ring = false) {
    const edges = [], points = [], added = [], removed = [];
    const connect = (i,j) => edges.push([Math.min(i,j),Math.max(i,j)]);
    const point = (x,y) => points.push([Math.round(x*100)/100,Math.round(y*100)/100]);
    function circle(n,r=182) {
      for (let i=0; i<n; i++) {
        const a = (i/n - .25)*Math.PI*2;
        point(Math.cos(a)*r,Math.sin(a)*r);
      }
    }
    function complete(n) {
      circle(n);
      if (n===55) {
        const ordered=points.slice();
        for (let i=0;i<n;i++) points[i]=ordered[(i*9)%n];
      }
      for (let i=0;i<n;i++) for (let j=0;j<i;j++) connect(j,i);
    }
    switch (drop) {
    case 'triangles': {
      const k = five ? 5 : 4, blocks = five ? 11 : 14;
      const local = five ? [[-1,-.33],[1,-.33],[0,-1.05],[.64,.88],[-.64,.88]]
                         : [[-1,0],[1,0],[0,-1],[0,1]];
      for (let b=0; b<blocks; b++) {
        const a = (b/blocks-.25)*2*Math.PI, start=b*k, r=five ? 33 : 26;
        for (const [x,y] of local) {
          point((168+y*r)*Math.cos(a)-x*r*Math.sin(a), (168+y*r)*Math.sin(a)+x*r*Math.cos(a));
        }
        for (let i=0;i<k;i++) for (let j=0;j<i;j++) {
          if (ring && i===1 && j===0) removed.push([start,start+1]);
          else connect(start+j,start+i);
        }
        if (ring) {
          connect(start+1, (b+1)%blocks*k);
          added.push(edges.at(-1));
        }
      }
      break;
    }
    case 'claw':
      for (let i=0;i<3;i++) point(-125,100*(i-1));
      for (let j=0;j<52;j++) {
        point(125, ((j*25)%52-25.5)*7.5);
        for (let i=0;i<3;i++) connect(i,3+j);
      }
      break;
    case 'degree':
      circle(55);
      for (let i=0;i<55;i++) connect(i,(i+1)%55);
      break;
    case 'order': complete(5); break;
    case 'none': complete(55); break;
    default: throw new Error('Unknown hypothesis');
    }
    return {order:points.length,edges,points,added,removed};
  }

  // Search the adjacency lists directly. No result is inferred from a preset label.
  function certify({order,edges}) {
    if (!Number.isInteger(order) || order < 1 || order > 56) throw new RangeError('Invalid order');
    const adj = Array.from({length:order},()=>new Set());
    for (const [a,b] of edges) {
      if (![a,b].every(i => Number.isInteger(i) && i>=0 && i<order) || a===b || adj[a].has(b))
        throw new Error('Invalid edge');
      adj[a].add(b);
      adj[b].add(a);
    }
    const vertices = adj.map((_,i)=>i);
    const visited = new Set();
    let components=0;
    for (const i of vertices) if (!visited.has(i)) {
      const stack = [i];
      visited.add(i);
      components++;
      while (stack.length) for (const j of adj[stack.pop()]) if (!visited.has(j)) {
        visited.add(j);
        stack.push(j);
      }
    }
    // Select vertices in increasing position, keeping only mutual neighbors (or non-neighbors).
    function subset(list,k,edge=true) {
      for (let i=0;i<=list.length-k;i++) {
        const v=list[i];
        if (k===1) return [v];
        const tail = subset(list.slice(i+1).filter(w=>adj[v].has(w)===edge), k-1,edge);
        if (tail) return [v,...tail];
      }
      return null;
    }
    let claw=null;
    for (const v of vertices) {
      const leaves=subset([...adj[v]],3,false);
      if (leaves) { claw=[v,...leaves]; break; }
    }
    function separatedTriangles() {
      for (const a of vertices) {
        const outside=vertices.filter(x=>x!==a && !adj[a].has(x));
        if (outside.length<3) continue;
        for (const b of adj[a]) if (b>a) for (const c of adj[a]) if (c>b && adj[b].has(c)) {
          const other=subset(outside.filter(x=>!adj[b].has(x) && !adj[c].has(x)),3);
          if (other) return [[a,b,c],other];
        }
      }
      return null;
    }
    const triangles=separatedTriangles(), clique=subset(vertices,6);
    const degrees=adj.map(row=>row.size), minimum=Math.min(...degrees), maximum=Math.max(...degrees);
    const conditions = {order:order>=55, degree:minimum>=3, claw:!claw, triangles:!triangles};
    const failures=Object.keys(conditions).filter(key=>!conditions[key]);
    return {order,minimum,maximum,components,conditions,failures,claw,triangles,clique};
  }
  globalThis.CliqueLab = {generate,certify};
})();
