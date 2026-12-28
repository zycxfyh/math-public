// Deterministic search/certificate generator, optional and untrusted.
// Lean checks every generated branch/color/cylinder witness. No solver oracle.
import { writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";
const outdir=process.argv[2];
if(!outdir)throw new Error("usage: node generate.mjs NEW-output-directory");
mkdirSync(outdir,{recursive:false});
function permutations(a){return a.length?a.flatMap((v,i)=>permutations(a.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]]}
const P=permutations([0,1,2,3,4]);
function triples(p){let a=[];for(let i=0;i<3;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<5;k++)a.push([p[i],p[j],p[k]]);return a}
const T=P.map(triples), sig=T.map(t=>new Set(t.map(x=>x.join(""))));
const B=P.map((_,i)=>1n<<BigInt(i));
const A=P.map((_,i)=>P.reduce((s,_,j)=>i!==j&&T[i].some(t=>sig[j].has(t.join("")))?s|B[j]:s,0n));
const cyl=T[0].map(t=>P.reduce((s,_,i)=>sig[i].has(t.join(""))?s|B[i]:s,0n));
const index=new Map(B.map((b,i)=>[b.toString(),i]));
function bits(x){let a=[];while(x){let b=x&-x;x^=b;a.push(index.get(b.toString()))}return a}
let counts={color:0,cyl:0,branch:0};
function visit(R,P,depth){
  const i=cyl.findIndex(c=>((R|P)&~c)===0n);
  if(i>=0){counts.cyl++;return {t:"c",v:i,n:1}}
  let groups=[];
  for(const v of bits(P)){let k=groups.findIndex(g=>(g&A[v])===0n);if(k<0)groups.push(B[v]);else groups[k]|=B[v]}
  if(depth+groups.length<=18){counts.color++;return {t:"g",v:groups.map(bits),n:1}}
  const v=bits(P).sort((a,b)=>bits(P&A[b]).length-bits(P&A[a]).length)[0];
  counts.branch++;
  const l=visit(R|B[v],P&A[v],depth+1),r=visit(R,P&~B[v],depth);
  return {t:"b",v,l,r,n:1+l.n+r.n};
}
const tree=visit(1n,A[0],1);
writeFileSync(join(outdir,"tree.json"),JSON.stringify(tree));
writeFileSync(join(outdir,"counts.json"),JSON.stringify(counts));
function show(c){
  if(c.t==="b")return "(.branch "+c.v+" "+show(c.l)+" "+show(c.r)+")";
  if(c.t==="c")return "(.cyl "+c.v+")";
  return "(.color ["+c.v.map(g=>"["+g.join(",")+"]").join(",")+"])";
}
const out=[];let ix=0;
function emit(t,R,P){
  const id=ix++,header="theorem g"+id+" : Goal adjacent cylinders ["+R.join(",")+"] ["+bits(P).join(",")+"] := ";
  if(t.n<=80){out.push(header+"ck_sound adjacent cylinders adjacent_diag _ _ "+show(t)+" (by decide)\n");return id}
  const l=emit(t.l,[...R,t.v],P&A[t.v]),r=emit(t.r,R,P&~B[t.v]);
  out.push(header+"by exact branch_goal _ _ "+t.v+" g"+l+" g"+r+"\n");
  return id;
}
emit(tree,[0],A[0]);
let groups=[],cur="";
for(const l of out){if(cur.length+l.length>13000){groups.push(cur);cur=""}cur+=l}if(cur)groups.push(cur);
for(let i=0;i<groups.length;i++){
  const s="import "+(i?"UlamProof"+(i-1):"UlamCombine")+"\nnamespace UlamFive\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"+groups[i]+"end UlamFive\n";
  writeFileSync(join(outdir,"UlamProof"+i+".lean"),s);
}
console.log({counts,theorems:out.length,groups:groups.length});

