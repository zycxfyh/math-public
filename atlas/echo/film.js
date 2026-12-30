// Original mathematical short. World coordinates are 1600 × 900.
(()=>{
"use strict";
const {t:say,zh}=UI;
const c=document.querySelector('#movie'),g=c.getContext('2d');
const W=1600,H=900,M=Math,pi=M.PI,tau=2*pi;
const clock=TwoClocks, returns=clock.counts;
const mint="#78f1cc",amber="#ffb779",snow="#f4f4e9",paper="#b7cbce",gold="#ffdf85",muted="#95afb5",grid="#355061",navy="#0a1924",dark="#061826";
const serif=zh?'"Noto Serif SC","SimSun",serif':'Georgia,serif',sans=zh?'"Microsoft YaHei",sans-serif':'"Segoe UI",sans-serif',numbers='Georgia,"Noto Serif SC","SimSun",serif',mono='Consolas,"Microsoft YaHei",monospace';
const clamp=x=>M.min(1,M.max(0,x)),lin=(x,a,b)=>clamp((x-a)/(b-a)),ease=x=>x*x*(3-2*x),sw=(x,a,b)=>ease(lin(x,a,b));
const move=(a,b,s)=>a+(b-a)*s,at=(v,x,y,r)=>[x+r*M.sin(tau*v/21),y-r*M.cos(tau*v/21)];
const fmt=x=>x.toLocaleString("en-US");
function alpha(f,task){if(f<=0)return;g.save();g.globalAlpha*=f;task();g.restore()}
function line(x1,y1,x2,y2,col,w=1,dash=[]){
  g.save();g.strokeStyle=col;g.lineWidth=w;g.setLineDash(dash);
  g.beginPath();g.moveTo(x1,y1);g.lineTo(x2,y2);g.stroke();g.restore();
}
function dot(x,y,r,fill,edge,w=1){g.beginPath();g.arc(x,y,r,0,tau);if(fill){g.fillStyle=fill;g.fill()}if(edge){g.lineWidth=w;g.strokeStyle=edge;g.stroke()}}
function pill(x,y,w,h,r,col){g.fillStyle=col;g.beginPath();g.roundRect(x,y,w,h,r);g.fill()}
function label(s,x,y,size,col=snow,font=sans,weight=500,align="center",bound=0){
  g.font=weight+' '+size+'px '+font;g.textAlign=align;g.textBaseline='middle';g.fillStyle=col;
  const m=g.measureText(s).width;
  if (bound && m>bound)g.fillText(s,x,y,bound);else g.fillText(s,x,y);
}
function lead(s,x,y,size,col=snow,bound=1400){label(s,x,y,size,col,serif,700,"center",bound)}
function fade(t,a,b,fn){
  const f=sw(t,a,a+.32)*(1-sw(t,b-.20,b));
  alpha(f,()=>{g.translate(0,(1-sw(t,a,a+.44))*12);fn()});
}
function polar(x,y,r,a){return [x+r*M.cos(a),y+r*M.sin(a)]}
const qr=qrcode(0,'M');
const url="zycxfyh.github.io/math-public/echo"+(zh?".zh":"")+".html";
qr.addData("https://"+url+"?k=7&first=7&pair=22#fold","Byte");qr.make();
function code(x,y){
 const n=qr.getModuleCount(),s=7;
 g.fillStyle="#fff";g.fillRect(x-4*s,y-4*s,(n+8)*s,(n+8)*s);
 g.fillStyle="#0a1c29";for(let j=0;j<n;j++)for(let i=0;i<n;i++)if(qr.isDark(j,i))g.fillRect(x+i*s,y+j*s,s+.06,s+.06);
}
const ground=document.createElement('canvas');
ground.width=c.width;ground.height=c.height;
{
 const bg=ground.getContext("2d");bg.scale(c.width/W,c.height/H);
 bg.fillStyle=dark;bg.fillRect(0,0,W,H);
 for (const [x,y,r,col] of [[240,385,705,'#0b3539'],[1370,450,716,'#2b2529']]){
  const grad=bg.createRadialGradient(x,y,0,x,y,r);grad.addColorStop(0,col);grad.addColorStop(1,'rgba(7,24,34,0)');bg.fillStyle=grad;bg.fillRect(0,0,W,H);
 }
 for(let x=24;x<W;x+=36)for(let y=24;y<H;y+=36){
  bg.fillStyle='rgba(184,216,223,.105)';bg.fillRect(x,y,1.6,1.6)
 }
}
function anchor(t,n,title){
 const x=100,y=67;
 for(let i=0;i<7;i++)line(...polar(x,y,21,i*tau/7+t*.021),...polar(x,y,21,(i+3)*tau/7+t*.021),mint,1.8);
 label("MATH  /  PUBLIC",141,68,22,paper,mono,600,'left');
 label("0"+n+"    "+title,1512,69,22,muted,mono,500,'right');
 line(78,114,1522,114,grid,1);line(78,114,78+1444*t/96,114,mint,2.4);
}
function cap(s,v="",col=paper){
 globalThis.clockCaption=s+(v&&!v.startsWith("zycxfyh.")?" "+v:"");
 label(s,800,v?782:806,40,snow,sans,550,'center',1435);
 if(v)label(v,800,843,27,col,sans,450,'center',1435);
}
function ring(x,y,r,j,t,opt={}) {
 const col=j===6?mint:amber,progress=sw(t,0,1.55);
 const position=i=>at(i,x,y,r);
 g.lineWidth=2.5;g.strokeStyle=col;
 alpha(.75,()=>{g.beginPath();g.arc(x,y,r,-pi/2,-pi/2+tau*progress);g.stroke()});
 for(let i=0;i<21;i++){
   const a=position(i),b=position(i+j),q=sw(t,.3+i*.058,1.15+i*.058);
   alpha(.36*q,()=>line(...a,move(a[0],b[0],q),move(a[1],b[1],q),col,1.8));
 }
 const colStrength=opt.pulse??0;
 const a=position(0);
 for(const u of [1,-1,j,-j]){
   const b=position(u);
   alpha(sw(t,1.2,2.3)*.95,()=>{
    line(...a,...b,col,4);
    if(t>2&&colStrength>0&&colStrength<1){
      dot(move(a[0],b[0],colStrength),move(a[1],b[1],colStrength),8.5,snow,col,2);
    }
   });
 }
 for(let i=0;i<21;i++){
   const v=i>10?i-21:i,hi=i===0||M.abs(v)===j||M.abs(v)===1;
   const a=position(i);
   alpha(sw(t,i*.044,i*.044+.27),()=>{
     dot(...a,hi?7.2:4.1,i===0?snow:col);
     const pos=at(i,x,y,r+30);
     if(hi||opt.all)label(i,...pos,hi?23:17,hi?snow:muted,mono,hi?700:400);
   });
 }
 if(opt.k!=null){
   alpha(.74,()=>dot(x,y,r*.31,navy));
   label(j===6?"A":"B",x,y,46,col,numbers,600);
 }
}
function start(t){
 const a=sw(t,7.3,8.7),y=move(441,407,a),r=move(190,151,a);
 fade(t,-.1,7.9,()=>lead(say("Which clock gives itself away?","两只钟，谁先露馅？"),800,185,zh?60:52,snow,zh?1400:710));
 fade(t,8,15.8,()=>lead(t<13.65?say("Which has more ways home?","哪只钟的回家走法多？"):say("One more step. Still a tie?","再走一步，还会平吗？"),800,182,zh?50:45,snow,zh?1400:710));
 fade(t,15.8,21.5,()=>lead(say("At seven, A leads by two.","第七步，A 多出两种。"),800,179,zh?54:50,snow,zh?1400:715));
 const k=t<8?null:t>=16?7:M.min(6,M.floor((t-8)/.92)+1);
 for(const [j,x,who,col] of [[6,410,"A",mint],[8,1190,"B",amber]]){
   ring(x,y,r,j,t,{all:true,pulse:t<7?((t-2)*.65)%1:0,k});
   fade(t,.4,7.7,()=>label(who+"     ±1    ±"+j,x,705,36,col,mono,600));
   if(k!==null)alpha(sw(t,8,8.32),()=>{
     const count=who==="A"?returns[k].a:returns[k].b;
     label(fmt(count),x,664,91,col,numbers,600);
   });
 }
 fade(t,0,7.55,()=>cap(say("Start at 0 on a clock with 21 marks. Backtracking is allowed.","每只钟有 21 格。从 0 出发，可以走回头路。"),say("Four choices per step. Finish at 0 to count as a return.","每步各有四个选择。最后停在 0，就算回家。")));
 if(k!==null){
   label(say("Step ","第 ")+k+say(""," 步"),800,357,39,paper,sans,600);
   label(k===7?">":"=",800,458,100,k===7?gold:snow,numbers,550);
 }
 fade(t,7.9,13.7,()=>cap(say("Only the final position matters. Different orders count separately.","每条路线只看终点。顺序不同，分开数。")));
 fade(t,13.7,15.92,()=>cap(say("Both have 440. Make a prediction.","两边都是 440。先猜一个答案。")));
 fade(t,15.92,21.5,()=>cap(say("16,384 walks on each clock. Just two more returns on A.","各有 16,384 种走法，回来的却只差两种。"),say("Where are those two extra walks?","怎样找到这两条落单的路线？"),gold));
}
function mapping(t){
 fade(t,21.5,30.5,()=>{
  lead(say("Turn each step into two signs","把一步拆成两个正负号"),800,191,56);
  const cols=[["+", "+", "+1", "+1"],["−","−","−1","−1"],["+","−","−6","+8"],["−","+","+6","−8"]];
  const tags=[say("First row","第一行"),say("Second row","第二行"),say("Clock A","A 钟"),say("Clock B","B 钟")],colors=[paper,paper,mint,amber];
  for(let j=0;j<4;j++)label(tags[j],190,317+j*104,31,colors[j],sans,550,'left',198);
  line(175,474,1428,474,grid,2);
  for(let i=0;i<4;i++){
   const x=508+244*i;
   const mark=sw(t,22.1+i*.9,22.53+i*.9);
   const hi=sw(t,22.3+i*.9,22.6+i*.9)*(1-sw(t,23.2+i*.9,23.5+i*.9));
   alpha(.08*mark+.085*hi,()=>pill(x-92,261,184,433,20,paper));
   for(let j=0;j<4;j++)alpha(j<2?mark:sw(t,22.42+i*.9,22.86+i*.9),()=>{
     label(cols[i][j],x,317+j*104,j<2?65:58,colors[j],mono,600);
   });
  }
  if(t<26.5)cap(say("Each column is one possible move. Two coins suffice.","每列都是一种走法。两枚硬币就够了。"));
  else cap(say("The same signs give one instruction on each clock.","同一列符号，在两只钟上各对应一条指令。"),say("Call the sums of the two rows P and Q.","把每一行的符号加起来，分别记作 P 和 Q。"));
 });
}
function columns(t){
 const rows=[-7,-5,-3,-1,1,3,5,7];
 fade(t,30.5,40.5,()=>{
   lead(say("The first test","先过第一关"),800,193,58);
   label(say("P is a sum of seven signs, each +1 or −1.","P 是七个 ±1 的和。"),800,282,34,paper);
   for (const [i,v] of rows.entries()){
     const loud=M.abs(v)===7, x=191+i*174;
     const m=sw(t,35+i*.095,35.7+i*.095);
     alpha(sw(t,30.85+i*.11,31.22+i*.11)*(loud?1:1-.7*m),()=>{
       dot(x,404,60,null,loud&&m>.2?gold:grid,2.4);
       label(v>0?'+'+v:'−'+(-v),x,407,50,loud&&m>.2?gold:snow,mono,600);
       if(!loud)alpha(m,()=>line(x-37,439,x+37,369,amber,4));
     });
   }
   alpha(sw(t,31.9,32.45),()=>{
    label(say("A    Twice the displacement  =  −5P + 7Q","A    2 × 位移  =  −5P + 7Q"),800,546,38,mint,mono,550);
    label(say("B    Twice the displacement  =   9P − 7Q","B    2 × 位移  =   9P − 7Q"),800,620,38,amber,mono,550);
   });
   if(t<35.9)cap(say("Try the four columns to see how the displacements add up.","把四种指令代入，可以算出总位移。"),say("To come home, the displacement must be a multiple of 21.","想回到 0，位移就得是 21 的倍数。"));
   else cap(say("Both expressions reduce to 2P modulo 7.","模 7 看，两式都等于 2P。"),say("P must be a multiple of 7. Only +7 and −7 are possible in seven steps.","所以 P 必须是 7 的倍数。七步时只剩下 +7 和 −7。"),gold);
 });
}
function residues(t){
 fade(t,40.5,48.5,()=>{
   lead(say("Fix P = +7. Look at Q modulo 3.","固定 P = +7，再看 Q 除以 3 的余数"),800,189,51);
   label(say("A needs P + Q divisible by 3.      B needs Q divisible by 3.","A 要 P + Q 被 3 整除。      B 要 Q 被 3 整除。"),800,283,34,paper);
   const fx=sw(t,44.4,45.3);
   for(const [r,x,who,col,text] of [[0,380,"B",amber,"42"],[1,800,"×",paper,"43"],[2,1220,"A",mint,"43"]]){
     alpha(sw(t,41.15+r*.41,41.7+r*.41),()=>{
      label(say("Mod 3 → ","余 ")+r,x,378,29,col,mono,650);
      dot(x,505,82,r===1?'#203341':navy,col,3);
      label(who,x,510,69,col,numbers,600);
      alpha(fx,()=>label(text+say(" ways"," 种"),x,657,39,r===1?muted:snow,sans,550));
     });
   }
   cap(say("There are 128 ways to choose the second row.","Q 一共有 128 种正负号排法。"),say("Neither clock accepts a final height with remainder 1.","除以 3 余 1 的高度，哪边都不接受。"));
 });
}
function graph(t,d,x0,x1,y0,y1,top,bottom,rise,angle,trace){
 const {k,heights:a,hit,wall:w}=d;
 const h=a[hit],co=(i,v)=>[move(x0,x1,i/k),move(y0,y1,(top-v)/(top-bottom))];
 for(let y=bottom;y<=top;y++){
   const blocked=clock.mod(y,3)===w, py=co(0,y)[1];
   line(x0-16,py,x1+32,py,blocked?gold:grid,blocked?1.9:1,blocked?[10,10]:[]);
   label(String(y).replace('-','−'),x0-43,py,23,blocked?gold:muted,mono,500,'right');
 }
 for(let i=0;i<=k;++i){
   const x=co(i,0)[0];
   line(x,y0-7,x,y1+10,grid,1);
   label(i,x,y1+43,22,muted,mono);
 }
 const before=k%2?mint:amber, after=k%2?amber:mint;
 function path(points,percent,col,stroke,dashed,from=0,showdots=true){
   for(let i=from;i<points.length-1;i++){
     const p=clamp(percent-i);
     if(!p)break;
     const a1=co(i,points[i]),a2=co(i+1,points[i+1]);
     const x=move(a1[0],a2[0],p),y=move(a1[1],a2[1],p);
     line(...a1,x,y,col,stroke,dashed?[11,9]:[]);
     if(showdots){dot(...a1,6,col);dot(x,y,8,col)}
   }
 }
 path(a,rise,before,6.5,false);
 if(hit>=0 && rise>=hit){
   if(angle>0) {
     const b=a.map((v,i)=>i>hit?h+(v-h)*M.cos(pi*angle):v);
     path(b,k,after,6,false,hit);
   }
   const z=co(hit,h);
   alpha(.22,()=>dot(...z,20+5*M.sin(t*3),gold));
   dot(...z,11,gold,navy,3);
   if(trace){
     label("Q = "+a.at(-1),x1+68,co(k,a.at(-1))[1],26,mint,mono,600,'left');
     alpha(sw(angle,.86,1),()=>label("Q = −3",x1+68,co(k,-3)[1],26,amber,mono,600,'left'));
   }
 }
}
function turn(t){
 fade(t,48.5,60.5,()=>{
   const d=clock.fold(7,1,22), r=3*lin(t,49.1,51.2)+4*lin(t,52.5,54.7);
   const angle=sw(t,55.4,57.2)-sw(t,58.4,59.1)+sw(t,59.35,60.06);
   lead(t<55?say("Track the running sum of the second row","记录第二行的累计和"):say("Fold the tail at the first dashed line it touches","沿第一次碰到的虚线，翻折后半段"),800,181,t<55?53:49);
   graph(t,d,228,1280,271,640,5,-3,r,angle,r===7);
   if(t<52.5)cap(say("Each + goes up one. Each − goes down one.","每个 + 上升一格，每个 − 下降一格。"),say("Step 3 touches a dashed line for the first time.","第 3 步，第一次碰到了虚线。"));
   else if(t<55.4)cap(say("Keep going. The endpoint is 5, with remainder 2.","继续走，终点是 5，除以 3 余 2。"),say("This walk returns on A.","这是一条 A 的回返路线。"),mint);
   else if(t<58.45)cap(say("Reflect across height 1. The 5 becomes −3.","翻过这条高度为 1 的线，5 变成 −3。"),say("The remainder is 0. Now B comes home.","现在余数为 0，B 刚好回家。"),amber);
   else cap(say("Fold again to get back to the original.","再翻一次就还原。"),say("Every return that touches a dashed line gets exactly one partner.","每条碰过线的回返路线，都有唯一的搭档。"));
 });
}
function lone(t){
  fade(t,60.5,69,()=>{
   const d=clock.fold(7,1,43),r=7*lin(t,61.12,65.9);
   lead(say("Which walk never touches a dashed line?","哪一条没碰到过虚线？"),800,188,54);
   graph(t,d,230,1348,290,636,1,-2,r,0,false);
   if(t<65.9)cap(say("Only one choice avoids the lines at each step.","要躲开虚线，每一步都只有一个选择。"),say("From 0 to −1 and back to 0.","从 0 到 −1，再回到 0。"));
   else cap(say("Seven steps put us at −1.","刚好七步，终点是 −1。"),say("Remainder 2 belongs to A. This walk has no partner.","它除以 3 余 2，归 A。这一条没有搭档。"),mint);
  });
}
function pairs(t){
 fade(t,69,76.5,()=>{
   lead(say("Match the walks in pairs","把能配上的摆在一起"),800,186,55);
   for(let side=0;side<2;side++){
     const x0=170+side*706;
     const start=69.36+side*1.25;
     alpha(sw(t,start,start+.4),()=>{
       label("P = "+(side===0?"+7":"−7"),x0+268,277,33,paper,mono,600);
       for(let col=0;col<7;col++)for(let row=0;row<6;row++){
         const q=row*7+col,x=x0+col*78, y=341+row*53;
         const s=sw(t,start+.12+.026*q,start+.41+.026*q);
         alpha(s,()=>{
           line(x,y,x+28,y,muted,2.1);
           dot(x,y,9,mint);
           dot(x+28,y,9,amber);
         });
       }
       const z=sw(t,start+1.45,start+2.1);
       alpha(z,()=>{
          dot(x0+559,474,24,null,gold,2);
          dot(x0+559,474,11,mint);
          label("A",x0+559,527,24,mint,numbers,600);
       });
       alpha(sw(t,start+1.72,start+2.28),()=>label(say("42 pairs + 1 left over","42 对  +  1 条落单"),x0+263,681,32,snow));
     });
   }
   if(t<72.65)cap(say("For P = −7, reverse every sign.","P = −7 时，将所有符号反过来就行。"));
   else cap(say("Each side has one extra walk on A.","两边各留下了一条 A 的路线。"),say("A has 86. B has 84. A difference of 2.","A 有 86 种，B 有 84 种。相差正好 2。"),gold);
 });
}
function reversal(t){
 fade(t,76.5,87.5,()=>{
   if(t<80) {
    lead(say("Do even lengths always tie?","偶数步总会打平吗？"),800,202,55);
    for (const [i,k] of [8,10,12,14].entries()){
      const x=268+i*355;
      alpha(sw(t,76.8+.57*i,77.25+.57*i),()=>{
       label(k+say(""," 步"),x,359,32,paper,sans,600);
       label(k===14?"?":"=",x,506,110,k===14?gold:snow,numbers,500);
      });
    }
    cap(say("Steps 8, 10 and 12 are ties.","第 8、10、12 步，都一样多。"));
   } else {
    lead(say("At fourteen, B leads by two","十四步，轮到 B 多出两种"),800,185,52);
    const r=14*lin(t,80.32,83.43);
    graph(t,clock.fold(14,1,5462),225,1360,276,552,2,-1,r,0,false);
    alpha(sw(t,83.22,83.91),()=>{
      label("A  "+fmt(returns[14].a),460,689,44,mint,mono,600);
      label("B  "+fmt(returns[14].b),1140,689,44,amber,mono,600);
    });
    if(t<83.65)cap(say("Only P = 0 or ±14 can work in fourteen steps.","十四步时，P 只剩下 0 或 ±14。"),say("The tests agree at P = 0. Here we show P = +14.","P = 0 时两边的条件相同。图中画的是 P = +14。"));
    else cap(say("For P = ±14 the unpaired walks have even length.","P = ±14 时，落单路线走了偶数步。"),say("The second row sums to 0. Both extra walks now belong to B.","第二行的和回到 0。这次，两条都归 B。"),amber);
   }
 });
}
function finish(t){
  alpha(sw(t,87.55,88.13),()=>{
    lead(say("Listen for the leader","听听哪只钟领先"),545,219,53,snow,872);
    for(let i=0;i<16;i++){
      const k=i+1,r=returns[k].result;
      const x=180+105*(i%8), y=i<8?381:555;
      const q=lin(t,88.25+i*.34,88.47+i*.34);
      label(k,x,y-53,24,muted,mono);
      const a=r==="A",b=r==="B",col=a?mint:b?amber:paper;
      dot(x,y,31,null,grid,2);
      alpha(q,()=>label(a?"A":b?"B":"=",x,y,37,col,numbers,650));
      if(t>=88.25+i*.34 && t<88.59+i*.34)dot(x,y,39,null,col,2.8);
    }
    label(say("Rising → A    /    Falling → B    /    Same → tie","上行 A 多    /    下行 B 多    /    同音打平"),540,667,25,paper,sans,500);
    code(1256-M.floor(qr.getModuleCount()*3.5),290);
    label(say("Scan to fold a walk","扫码翻一条路线"),1258,649,31,snow,sans,600);
    cap(say("A leads at odd lengths from 7. B leads at even lengths from 14.","奇数步从 7 起 A 多，偶数步从 14 起 B 多。"),url,mint);
  });
}
globalThis.drawClocks=t=>{
 globalThis.clockCaption="";
 g.setTransform(1,0,0,1,0,0);g.drawImage(ground,0,0);
 g.setTransform(c.width/W,0,0,c.height/H,0,0);g.lineCap="round";g.lineJoin="round";
 const index=t<21.5?1:t<40.5?2:t<60.5?3:t<76.5?4:t<87.5?5:6;
 anchor(t,index,["",say("At seven","第七步"),say("Two rows","两行符号"),say("First contact","第一次触线"),say("Unpaired","落单的路线"),say("At fourteen","第十四步"),say("Sixteen beats","前十六拍")][index]);
 if(t<21.5)start(t);
 else if(t<30.5)mapping(t);
 else if(t<40.5)columns(t);
 else if(t<48.5)residues(t);
 else if(t<60.5)turn(t);
 else if(t<69)lone(t);
 else if(t<76.5)pairs(t);
 else if(t<87.5)reversal(t);
 else finish(t);
};
})();
