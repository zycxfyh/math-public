// A colour grows by the rectangle rule alone. The browser never downloads
// the answers. For a hint it searches the possible starting pins on this board.
(() => {
  "use strict";
  const levels = [
    0x0357,0x035b,0x035e,0x036e,0x03d5,0x03d9,0x0673,0x067a,
    0x166f,0x169f,0x16be,0x16eb,0x179e,0x19f6,0x1be5,
    0x1be7,0x1eeb,0x3dda
  ];
  const point = v => [v&1,(v>>1)&1,(v>>2)&1,v>>3];
  const vertices = Array.from({length:16},(_,i)=>i);
  const bits = m => vertices.filter(i=>m&(1<<i));
  const code = m => m.toString(16).padStart(4,"0");
  const pop = new Uint8Array(65536);
  for(let i=1;i<65536;i++)pop[i]=pop[i>>1]+(i&1);

  // The two edge directions at z must change disjoint sets of coordinates.
  // In particular, this is not the rule "any three labels determine the fourth".
  const rules = [];
  for(const x of vertices)for(const y of vertices)if(y>x)for(const z of vertices) {
    if(x===z||y===z||((x^z)&(y^z)))continue;
    const out=x^y^z,need=(1<<x)|(1<<y)|(1<<z);
    rules.push({x,y,z,out,need,add:1<<out});
  }
  rules.sort((a,b)=>a.out-b.out||a.need-b.need);
  function propagate(pins, steps) {
    let lit=pins;
    for(;;) {
      const r=rules.find(row=>!(lit&row.add)&&(lit&row.need)===row.need);
      if(!r)return lit;
      if(steps)steps.push(r);
      lit|=r.add;
    }
  }
  const cache=new Uint16Array(65536);
  function close(pins) {
    if(!Number.isInteger(pins)||pins<0||pins>65535)throw RangeError("invalid lamp mask");
    if(!pins)return 0;
    if(!cache[pins])cache[pins]=propagate(pins);
    return cache[pins];
  }
  function explain(pins) {
    const steps=[];
    const lit=close(pins);
    if(lit!==pins)propagate(pins,steps);
    return steps;
  }

  // Generate the symmetry orbit by independent bit flips and adjacent swaps.
  // Python instead visits all 384 choices of axis order and complement.
  const generators = [];
  for(let bit=1;bit<=8;bit*=2) {
    generators.push(vertices.map(i=>1<<(i^bit)));
    if(bit<8)generators.push(vertices.map(i=>1<<((i^(i>>1))&bit?i^(3*bit):i)));
  }
  function transform(m,permutation) {
    let s=0;
    for(let i=0;m;m>>=1,i++)if(m&1)s|=permutation[i];
    return s;
  }
  const byBoard=new Map();
  const orbits=levels.map((target,index)=>{
    const seen=new Map([[target,vertices]]);
    // Keep the first path from the representative. An inverse path lets
    // every variant carry the player's current pins without losing choices.
    for(const [mask,map] of seen)for(const g of generators) {
      const next=transform(mask,g);
      if(!seen.has(next))seen.set(next,map.map(i=>31-Math.clz32(g[i])));
    }
    const orbit=[...seen.keys()].sort((a,b)=>a-b);
    if(orbit[0]!==target)throw Error("unexpected canonical board");
    orbit.forEach((s,variant)=>{
      if(byBoard.has(s))throw Error("repeated board");
      byBoard.set(s,{index,variant,map:seen.get(s)});
    });
    return orbit;
  });
  function state(s,a=0,b=0) {
    if(!byBoard.has(s)||![a,b].every(p=>Number.isInteger(p)&&p>=0&&p<=65535&&pop[p]<=4)
        || (a&b) || ((a|b)&~s))throw RangeError("invalid board or pins");
    const x=close(a),y=close(b),shared=x&y,missing=s&~(x|y),spill=(x|y)&~s;
    const solved=!missing&&!spill,pinnedShared=(a|b)&shared;
    return {s,a,b,x,y,shared,pinnedShared,missing,spill,solved,bonus:solved&&!pinnedShared};
  }
  function rotate(position,offset=1) {
    const {index,variant,map}=byBoard.get(position.s);
    const orbit=orbits[index];
    const next=orbit[((variant+offset)%orbit.length+orbit.length)%orbit.length];
    const dest=byBoard.get(next).map;
    const move=[];
    map.forEach((v,i)=>{move[v]=1<<dest[i];});
    return state(next,transform(position.a,move),transform(position.b,move));
  }
  function record({s,a,b}) {
    const r=state(s,a,b);
    return {schema:"seventh-light/v1",board:code(s),pins:{a:bits(a),b:bits(b)},
      lit:{a:bits(r.x),b:bits(r.y)},shared:bits(r.shared),pinnedShared:bits(r.pinnedShared),
      missing:bits(r.missing),spill:bits(r.spill),solved:r.solved,bonus:r.bonus};
  }
  const byColour=(a,b)=>a[0]-b[0]||a[1]-b[1];
  const solutions=new Map();
  function bonusPairs(s) {
    if(!byBoard.has(s))throw RangeError("unknown board");
    if(solutions.has(s))return solutions.get(s);
    const choices=[];
    for(let pins=s;pins;pins=(pins-1)&s)if(pop[pins]<=4) {
      const lit=close(pins);
      if(!(lit&~s))choices.push({pins,lit});
    }
    const pairs=[];
    for(const {lit:x,pins:a} of choices)for(const {lit:y,pins:b} of choices) {
      if((x|y)===s && !(x&b) && !(y&a))pairs.push([a,b]);
    }
    if(!pairs.length)throw Error("missing bonus solution");
    pairs.sort(byColour);
    solutions.set(s,pairs);
    return pairs;
  }
  function hint({s,a,b}) {
    let edits=Infinity,u,v;
    for(const [x,y] of bonusPairs(s)) {
      const n=pop[a^x]+pop[b^y];
      if(n<edits){edits=n;u=x;v=y;}
    }
    for(const [operation,color,set] of [
      ["remove","a",a&~u],["remove","b",b&~v],["add","a",u&~a],["add","b",v&~b]
    ])if(set)return {edits,operation,color,lamp:bits(set)[0]};
    return {edits:0,operation:"done",color:null,lamp:null};
  }
  globalThis.LightBoard={levels,vertices,point,bits,code,pop,rules,close,explain,byBoard,orbits,
    state,rotate,record,bonusPairs,hint};
})();
