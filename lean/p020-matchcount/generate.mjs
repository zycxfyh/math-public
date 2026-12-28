// Optional untrusted finite search. The Lean checker, not this program,
// establishes lower/upper correctness. Usage: node generate.mjs n k ann|none depth new-dir
import { mkdirSync,writeFileSync } from 'node:fs';
import { join } from 'node:path';
const [ns,ks,as,ds,out]=process.argv.slice(2);
const n=Number(ns), k=Number(ks), ann=as==='none'?null:Number(as), d=Number(ds);
if(![2,4,6].includes(n)||k<1||k>n/2||!out||!Number.isInteger(d))throw Error('bounded n=2,4,6; rank k; ann|none; depth; new output dir');
mkdirSync(out,{recursive:false});
function perms(a){return a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]]}
const P=perms([...Array(n).keys()]), N=P.length,B=P.map((_,i)=>1n<<BigInt(i)), comps=[],direct=[],ids=new Map();
for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){
  ids.set(a*n+b,direct.length);let mask=0n;
  for(let i=0;i<N;i++)if(P[i][a]<P[i][b])mask|=B[i];direct.push({a,b,mask});
}
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)comps.push([ids.get(a*n+b),ids.get(b*n+a)]);
const targets=Array(n).fill(0n);let legal=0n;
P.forEach((p,i)=>{targets[p.indexOf(k-1)]|=B[i];let r=0;for(let j=0;j<n/2;j++)if(p[2*j]<k&&p[2*j+1]<k)r++;if(ann===null||ann===r)legal|=B[i]});
const syms=P.filter(p=>ann===null||Array.from({length:n/2},(_,j)=>Math.floor(p[2*j]/2)===Math.floor(p[2*j+1]/2)).every(Boolean));
const symTable=syms.map(p=>direct.map(({a,b})=>1<<ids.get(p[a]*n+p[b])));
const memo=Array.from({length:16},()=>new Map());
const terminal=s=>targets.findIndex(t=>(s&~t)===0n);
function can(s,d){if(terminal(s)>=0)return true;if(!d)return false;let v=memo[d].get(s);if(v!==undefined)return v;for(let [c,e] of comps){let y=s&direct[c].mask,z=s&direct[e].mask;if(!y||!z)continue;if(can(y,d-1)&&can(z,d-1)){memo[d].set(s,true);return true}}memo[d].set(s,false);return false}
const sigCache=new Map(),stateCache=new Map();
function signature(s){let t=0;for(let i=0;i<direct.length;i++)if((s&~direct[i].mask)===0n)t|=1<<i;return t}
function bitIds(x){let a=[];for(let i=0;i<direct.length;i++)if(x&(1<<i))a.push(i);return a}
function canonical(s){let sg=signature(s),z=sigCache.get(sg);if(z)return z;let bits=bitIds(sg),best=Infinity,bi=0;for(let j=0;j<syms.length;j++){let mask=0;for(let b of bits)mask|=symTable[j][b];if(mask<best){best=mask;bi=j}}let target=stateCache.get(best);if(target===undefined){target=legal;for(let b of bitIds(best))target&=direct[b].mask;stateCache.set(best,target)}z={sig:best,rel:syms[bi],s:target};sigCache.set(sg,z);return z}
const records=[],seen=new Map();
function no(s,d){let {sig,s:q}=canonical(s),key=sig+':'+d;if(seen.has(key))return seen.get(key);if(terminal(q)>=0)throw Error('terminal expected losing');let id=records.length;seen.set(key,id);let bits=bitIds(sig),witness=[];for(let i=0;i<n;i++)if(q&targets[i]){let t=q&targets[i],b=t&-t;witness.push(P[B.indexOf(b)]);if(witness.length===2)break}let rec={id,d,sig:bits.map(j=>[direct[j].a,direct[j].b]),witness,branches:[]};records.push(rec);if(!d)return id;for(let [c,e] of comps){let y=q&direct[c].mask,z=q&direct[e].mask;if(!y||!z){rec.branches.push({cmp:[direct[c].a,direct[c].b],constant:!!y});continue}let bad=!can(y,d-1)?y:!can(z,d-1)?z:0n;if(!bad)throw Error('not losing');let cn=canonical(bad),ref=no(cn.s,d-1);rec.branches.push({cmp:[direct[c].a,direct[c].b],yes:bad===y,rel:cn.rel,ref})}return id}
function upper(s,d){let v=terminal(s);if(v>=0)return ['l',v];for(let [c,e] of comps){let y=s&direct[c].mask,z=s&direct[e].mask;if(!y||!z)continue;if(can(y,d-1)&&can(z,d-1))return ['b',direct[c].a,direct[c].b,upper(y,d-1),upper(z,d-1)]}throw Error('no upper')}
if(!can(legal,d)||can(legal,d-1))throw Error('target depth not exact');
const root=no(legal,d-1), up=upper(legal,d);
const recs=records.slice().sort((a,b)=>a.d-b.d||a.id-b.id),remap=new Map(recs.map((r,i)=>[r.id,i]));
const pack=p=>p.reduce((a,x,i)=>a+x*n**i,0),base=n**n;
const packed=recs.map(r=>({sig:r.sig.reduce((s,[a,b])=>s+2**ids.get(a*n+b),0),d:r.d,w1:pack(r.witness[0]),w2:pack(r.witness[1]),choices:r.branches.map(x=>x.constant!==undefined?0:1+2*(remap.get(x.ref)*base+pack(x.rel))+(x.yes?1:0))}));
writeFileSync(join(out,'certificate.json'),JSON.stringify({n,k,ann,depth:d,root:remap.get(root),records:packed,up}));
console.log({n,k,ann,d,rows:records.length,syms:syms.length,root:remap.get(root)});

