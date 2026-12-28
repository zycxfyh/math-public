// Discovery algorithm (not a trusted proof checker). Emits witness table as JSON.
// Run with node generator.mjs; output stdout. No external dependencies.
const patterns = new Map();
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++)for(let d=-3;d<=3;d++){
  if(a===0&&b===0&&c===0&&d===0)continue;
  const m=new Map();
  for(let x=0;x<16;x++){
    const y=a*(x&1)+b*((x>>1)&1)+c*((x>>2)&1)+d*((x>>3)&1);
    m.set(y,(m.get(y)||0)|(1<<x));
  }
  for(const [rhs,mask] of m){
    if(!patterns.has(mask)||Math.abs(a)+Math.abs(b)+Math.abs(c)+Math.abs(d)<patterns.get(mask).slice(0,4).reduce((s,v)=>s+Math.abs(v),0))
      patterns.set(mask,[a,b,c,d,rhs]);
  }
}
const ptn=[...patterns.keys()], N=65536;
const dist=new Uint8Array(N).fill(255), choice=new Uint16Array(N);
dist[0]=0;
for(let s=1;s<N;s++){
  const b=s&-s;
  for(const p of ptn)if((p&b)&&((p&s)===p)){
    const k=1+dist[s^p];
    if(k<dist[s]){dist[s]=k;choice[s]=p;}
  }
}
const ids=new Map(ptn.map((p,i)=>[p,i])), rows=[], histogram={};
for(let s=0;s<N;s++){
  histogram[dist[s]]=(histogram[dist[s]]||0)+1;
  const row=[];
  for(let t=s;t;){const p=choice[t];if(!p)throw Error('no witness');row.push(ids.get(p));t^=p;}
  rows.push(row);
}
console.log(JSON.stringify({patterns:[...patterns.entries()],histogram,rows}));

