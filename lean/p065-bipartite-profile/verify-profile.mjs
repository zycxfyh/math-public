// Independent small-domain audit: exact integer DP against the explicit
// one-exception candidate formula; no graph search or model calls.
import {performance} from 'node:perf_hooks';
const f=(m,x)=>(x*(m-x))**2;
function formulaLow(k,m,a) {
  const r=Math.floor(a/m),t=k-r-1,out=[];
  if(a===k*m)out.push(0);
  for(let z=0;z<=Math.floor(m/2);z++){
    if(r>=k)continue;
    const b=a-r*m-z;
    if(b<0)continue;
    const d=t===0?0:Math.floor(b/t),e=t===0?0:b%t;
    if(2*d>m || (e>0&&2*(d+1)>m) || r*m+z+t*d+e!==a || z+t*d+e>=m)continue;
    out.push(f(m,z)+(t-e)*f(m,d)+e*f(m,d+1));
  }
  return out;
}
function formula(k,m,a){
  if(a>k*m)return null;
  const rows=[...formulaLow(k,m,a),...formulaLow(k,m,k*m-a)];
  if(rows.length>2*(Math.floor(m/2)+2))throw new Error('size bound');
  return Math.min(...rows);
}
const start=performance.now();
let rows=0, transitions=0, discrepancies=[], maxima=[];
for(let m=1;m<=30;m++){
  let dp=[0];
  for(let k=1;k<=8;k++){
    const next=Array(k*m+1).fill(Infinity);
    for(let a=0;a<dp.length;a++)for(let x=0;x<=m;x++){
      transitions++;
      next[a+x]=Math.min(next[a+x],dp[a]+f(m,x));
    }
    dp=next;
    for(let a=0;a<=k*m;a++){
      rows++; const actual=formula(k,m,a);
      if(actual!==dp[a])discrepancies.push({k,m,a,actual,expected:dp[a]});
    }
    if((m===6||m===12)&&k>=2)maxima.push({k,m,B_squared:Math.max(...dp)});
  }
}
const invalidGuard=formula(3,6,19)===null;
const asymmetric=formula(2,9,4)===388&&f(9,4)===400&&2*f(9,2)===392;
if(discrepancies.length||!invalidGuard||!asymmetric) process.exitCode=1;
console.log(JSON.stringify({domain:'1<=k<=8, 1<=m<=30, all 0<=a<=km', rows,transitions,discrepancies,invalidGuard,asymmetric,maxima,wall_ms:performance.now()-start,node:process.version},null,2));
