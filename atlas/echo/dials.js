// Integer-only clock detective. Pure module shared by the browser and Node tests.
(() => {
  "use strict";
  const LIMIT = 28;
  const SIZES = Array.from({length: 22}, (_,i) => 9+2*i);
  const gcd = (a,b) => b ? gcd(b,a%b) : a;
  const compare = ([a,b],[c,d]) => a-c || b-d;
  const catalog = new Map();

  function relabel(n, jumps, u) {
    return jumps.map(a => Math.min(a*u%n,n-a*u%n)).sort((a,b) => a-b);
  }

  function powers(n,[a,b],limit=LIMIT) {
    // d[i] counts all walks ending at i. Keep large counts exact everywhere.
    const steps = [a,n-a,b,n-b];
    let d = Array.from({length:n}, (_,i) => BigInt(i===0));
    const out = [1n];
    for(let k=1;k<=limit;k++) {
      d = d.map((_,v) => steps.reduce((r,h) => r+d[(v+h)%n],0n));
      out.push(d[0]);
    }
    return out;
  }

  function family(n) {
    if(!SIZES.includes(n)) throw new RangeError("odd size in 9..51 required");
    if(catalog.has(n)) return catalog.get(n);
    const units = Array.from({length:n},(_,i) => i).filter(i => gcd(n,i)===1);
    const orbits = new Map();
    // Use the least image of every raw jump set as its representative.
    for(let a=1;a<Math.floor(n/2);a++) for(let b=a+1;b<=Math.floor(n/2);b++) {
      const pair = [a,b];
      let rep=pair, factor=1;
      for(const u of units) {
        const image=relabel(n,pair,u);
        if(compare(image,rep)<0) {rep=image;factor=u;}
      }
      const id = rep.join();
      if(!orbits.has(id)) orbits.set(id,{jumps:rep, members:[], counts:powers(n,rep)});
      orbits.get(id).members.push({pair,factor});
    }
    const rows=[...orbits.values()].sort((a,b)=>compare(a.jumps,b.jumps));
    catalog.set(n,rows);
    return rows;
  }

  function questions(steps) {
    if(!Array.isArray(steps) || steps.length < 1 || steps.length > 2 ||
      new Set(steps).size !== steps.length ||
      !steps.every(k => Number.isInteger(k) && k>=1 && k<=LIMIT)) {
      throw new RangeError("one or two distinct lengths in 1..28 required");
    }
    return [...steps].sort((x,y)=>x-y);
  }

  function buckets(rows,ks) {
    const groups = new Map();
    for(const r of rows) {
      const id=ks.map(k=>r.counts[k]).join("/");
      if(!groups.has(id)) groups.set(id,[]);
      groups.get(id).push(r);
    }
    return groups;
  }

  function probe(n,steps) {
    const ks = questions(steps), rows=family(n), seen=new Map();
    let witness=null;
    const readings=rows.map(r => {
      const counts=ks.map(k=>String(r.counts[k])), id=counts.join("/");
      if(seen.has(id) && !witness) {
        const left=seen.get(id);
        const splitAt=r.counts.findIndex((v,i)=>left.counts[i]!==v);
        if(splitAt<1) throw Error("missing separation witness");
        witness={left:left.jumps,right:r.jumps,same:counts,splitAt,
          splitCounts:[left,r].map(row=>String(row.counts[splitAt]))};
      }
      if(!seen.has(id)) seen.set(id,r);
      return {jumps:r.jumps,copies:r.members.length,counts};
    });
    return {schema:"clock-detective/v1",n,steps:ks,pairs:rows.reduce((r,x)=>r+x.members.length,0),
      classes:rows.length,groups:seen.size,readings,witness};
  }

  function plan(n,budget) {
    if(![1,2].includes(budget)) throw new RangeError("budget 1 or 2 required");
    const rows=family(n);
    let rejected=0;
    for(let high=1;high<=LIMIT;high++) {
      for(let low=0;low<(budget===1?1:high);low++) {
        const steps=low?[low,high]:[high];
        if(buckets(rows,steps).size===rows.length) return {steps,rejected};
        rejected++;
      }
    }
    throw Error("no separating schedule in the supported range");
  }
  function sweep(steps) {
    const ks=questions(steps);
    const scores=SIZES.map(n=>{
      const rows=family(n);
      return {n,groups:buckets(rows,ks).size,classes:rows.length};
    });
    return {schema:"clock-sweep/v1",steps:ks,tested:scores.length,solved:scores.filter(s=>s.groups===s.classes).length,scores};
  }

  // A long jump either occupies the new position or leaves it unused.
  function piles(m) {
    if(!Number.isInteger(m)||m<0||m>127)throw new RangeError("positions outside 0..127");
    const rows=[[1n,0n,0n]];
    while(rows.length<=m) {
      const [a,b,c]=rows.at(-1);
      rows.push([a+c,b+a,c+b]);
    }
    return rows;
  }

  function horizon(limit) {
    if(!Number.isInteger(limit)||limit<0||limit>126)throw new RangeError("choose a limit in 0..126");
    const m=Math.max(7,6*Math.ceil(limit/6)+1),n=3*m,jumps=[[1,m-1],[1,m+1]];
    const [u,v]=jumps.map(p=>powers(n,p,m));
    if(u.findIndex((x,k)=>x!==v[k])!==m||u[m]-v[m]!==2n)throw Error("inconsistent horizon");
    return {schema:"clock-horizon/v1",limit,n,jumps,tiedCounts:u.slice(0,m).map(String),splitAt:m,
      splitCounts:[String(u[m]),String(v[m])],scope:"ClockHorizon.different_clocks"};
  }
  globalThis.ClockDetective = {LIMIT,SIZES,family,questions,relabel,powers,buckets,probe,plan,sweep,horizon,piles};
})();
