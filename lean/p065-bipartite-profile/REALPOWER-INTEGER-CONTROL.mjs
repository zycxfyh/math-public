console.log(JSON.stringify((()=>{
// P065 general positive integer-power validation; exact BigInt.
// Independent bounded DP enumerates all admissible last coordinates.
// Formula uses only the new one-exception list and its complement.
const powers=[1,3,4,5,6,7];
const result={powers,k:[1,8],m:[1,18],rows:0,transitions:0,candidateRows:0,discrepancies:[],noExceptionCounterexample:null};
const start=Date.now();
for (const p of powers) for(let m=1;m<=18;m++){
 const w=Array.from({length:m+1},(_,x)=>BigInt(x*(m-x))**BigInt(p));
 let prev=[0n];
 for(let k=1;k<=8;k++){
  const dp=Array(k*m+1).fill(null);
  for(let a=0;a<=k*m;a++) for(let x=0;x<=m;x++){
   if(a-x<0 ||a-x>=prev.length)continue;
   let val=prev[a-x]+w[x];result.transitions++;
   if(dp[a]===null||val<dp[a])dp[a]=val;
  }
  const vals=(a,onlyBalanced=false)=>{
   const r=Math.floor(a/m), b=a-r*m,t=k-r-1;
   if(r===k)return [0n];
   let out=[];
   for(let z=0;z<=Math.floor(m/2);z++){
    if(z>b)continue; const rem=b-z;
    const d=t?Math.floor(rem/t):0,e=t?rem%t:0;
    if(z+t*d+e!==b||2*d>m||(e>0&&2*(d+1)>m))continue;
    if(onlyBalanced && t>0 && (Math.abs(z-d)>1 || (e>0&&Math.abs(z-(d+1))>1)))continue;
    const val=w[z]+BigInt(t-e)*w[d]+BigInt(e)*(w[d+1]??0n);
    out.push(val);result.candidateRows++;
   }
   return out
  };
  let max=0n,shores=[];
  for(let a=0;a<=k*m;a++){
   const cand=vals(a).concat(vals(k*m-a));
   let best=cand[0];for(let v of cand)if(v<best)best=v;
   result.rows++;
   if(best!==dp[a]){result.discrepancies.push({p,k,m,a,formula:String(best),dp:String(dp[a])});if(result.discrepancies.length>=10)throw Error("too many differences")}
   if(!result.noExceptionCounterexample){const only=vals(a,true).concat(vals(k*m-a,true));let onlyMin=null;for(let v of only)if(onlyMin===null||v<onlyMin)onlyMin=v;
    if(onlyMin===null||dp[a]<onlyMin)result.noExceptionCounterexample={p,k,m,a,dp:String(dp[a]),allTailBalanced:String(onlyMin)}
   }
   if(dp[a]>max){max=dp[a];shores=[a]}else if(dp[a]===max)shores.push(a);
  }
  prev=dp;
 }
}
result.wall_ms=Date.now()-start;
return result;
})(),null,2));
