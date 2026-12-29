console.log(JSON.stringify((()=>{
// Independent exact DP for the new saturation regime, not the earlier k<=8 census.
const res={tested:0,transitions:0,fail:[],earliest:[],m4Counterexample:null};
const start=Date.now();
for(let p=2;p<=5;p++)for(let m=2;m<=26;m++){
 let f=Array.from({length:m+1},(_,x)=>BigInt(x*(m-x))**BigInt(p));
 let w=f[1], sat=0n, bs=[];
 for(let b=0;b<m;b++){let v=BigInt(b)*w < f[b]?BigInt(b)*w:f[b];if(v>sat){sat=v;bs=[b]}else if(v===sat)bs.push(b)}
 let prev=[0n], first=null;
 for(let k=1;k<=m+1;k++){
  let dp=Array(k*m+1).fill(null);
  for(let a=0;a<=m*k;a++)for(let x=0;x<=m;x++)if(a-x>=0&&a-x<prev.length){
    let v=prev[a-x]+f[x];res.transitions++;if(dp[a]===null||v<dp[a])dp[a]=v;
  }
  let mx=dp.reduce((x,y)=>x>y?x:y,0n);
  if(mx===sat&&first===null)first=k;
  if(k>=Math.max(1,m-2)&&!(m===4&&p===2)){
   res.tested++;if(mx!==sat)res.fail.push({p,m,k,sat:String(sat),dp:String(mx)});
  }
  if(m===4&&p===2&&mx!==sat&&res.m4Counterexample===null)res.m4Counterexample={p,m,k,sat:String(sat),dp:String(mx)};
  prev=dp;
 }
 res.earliest.push({p,m,first,bs,sat:String(sat)});
}
res.wall_ms=Date.now()-start;return res;
})(),null,2));
