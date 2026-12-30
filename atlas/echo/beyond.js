// Compare fixed questions, then build clocks that escape any given cut-off.
(() => {
  "use strict";
  const {$,all,t,zh,params,int,update,share,download}=UI;
  const {LIMIT,SIZES,sweep,horizon,piles}=ClockDetective;
  const put=(s,value)=>{$(s).textContent=value;};
  const comma=n=>BigInt(n).toLocaleString("en-US");
  const suffix=zh?".zh.html":".html";
  const reduced=matchMedia("(prefers-reduced-motion: reduce)");
  const ask=$("#ask"),second=$("#second"),finder=$("#find");
  const limit=$("#limit"),at=$("#at"),slots=$("#slots");
  const readout=$("#summary");
  const svgNS="http://www.w3.org/2000/svg";
  let q=int("k",7,1,LIMIT),r=int("l",0,1,LIMIT);
  if(q===r)r=0;
  let bound=int("limit",Math.max(q,r),0,126);
  let trial,example,binRows,search=null;
  const setLink=(hash=UI.hash)=>{
    for(const key of [...params.keys()])if(!["k","l","limit","at","slots"].includes(key))params.delete(key);
    update({k:q,l:r||null,limit:bound,at:+at.value,slots:+slots.value},hash);
  };
  const node=(name,cls)=>{
    const e=document.createElement(name);
    if(cls)e.className=cls;
    return e;
  };

  // Number of groups is drawn as a fraction of a full turn, never a raw count.
  function makeDial(n) {
    const a=node("a","bx-dial");
    const svg=document.createElementNS(svgNS,"svg");
    svg.setAttribute("viewBox","0 0 70 70");
    svg.setAttribute("aria-hidden","true");
    const shape=(type,attrs)=>{
      const e=document.createElementNS(svgNS,type);
      for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);
      svg.append(e);
      return e;
    };
    const polar=(i,rad)=>{
      const t=i*2*Math.PI/n;
      return (35+rad*Math.sin(t)).toFixed(2)+" "+(35-rad*Math.cos(t)).toFixed(2);
    };
    let ticks="";
    for(let i=0;i<n;i++)ticks+="M"+polar(i,30.5)+" L"+polar(i,i===0?35:33.5);
    shape("path",{d:ticks,stroke:"currentColor","stroke-width":1.4});
    const track={cx:35,cy:35,r:26,fill:"none","stroke-width":3.5};
    shape("circle",{...track,stroke:"#355567"});
    const arc=shape("circle",{...track,stroke:"currentColor",pathLength:100,transform:"rotate(-90 35 35)"});
    const size=node("b"),ratio=node("span"),note=node("span","sr");
    size.textContent=n;
    a.append(svg,size,ratio,note);
    $("#dials").append(a);
    return ({groups,classes},ks)=>{
      const good=groups===classes;
      a.dataset.solved=String(good);
      a.href="detective"+suffix+"?n="+n+"&k="+ks[0]+(ks.length===2?"&l="+ks[1]:"")+"#board";
      ratio.textContent=groups+"/"+classes;
      note.textContent=t(" marks. Answer groups / graph types. "," 格，分组数 / 图类数。")+
        (good?t("All distinct.","全部分开。"):t("Some answers repeat.","还有相同回答。"));
      arc.setAttribute("stroke-dasharray",100*groups/classes+" 100");
    };
  }
  const dials=SIZES.map(makeDial);
  function showScore(finished=false) {
    if(q===r)r=0;
    ask.value=q;
    second.value=r;
    for(const o of second.options)o.disabled=+o.value===q;
    trial=sweep(r?[q,r]:[q]);
    trial.scores.forEach((score,i)=>dials[i](score,trial.steps));
    put("#hits",trial.solved+" / "+trial.tested);
    const miss=trial.scores.find(x=>x.groups<x.classes);
    readout.textContent=miss?t("First miss at "+miss.n+" marks. "+miss.classes+" types give only "+miss.groups+" distinct answers.",
      "最早在 "+miss.n+" 格失手。"+miss.classes+" 类钟只给出 "+miss.groups+" 种不同回答。"):
      (finished?t(q+" is the first single length to pass every size here. Can you defeat it on a larger clock?",
        q+" 是这里第一次全对的单问步数。换到更大的钟，还管用吗？"):
        t("Full marks within this sample. What if we build a larger clock?","这组样本全对。换到更大的钟，还管用吗？"));
    if(miss) {
      const a=node("a");a.textContent=t("See the pair","看这对钟");
      a.href=$("#dials").children[SIZES.indexOf(miss.n)].href;
      readout.append(" ",a);
    }
    put("#sweep-copy","");
    setLink();
  }
  function endSearch() {
    clearTimeout(search);search=null;
    finder.textContent=t("Search from 1","从 1 步开始找");
    finder.setAttribute("aria-pressed","false");
    readout.setAttribute("aria-live","polite");
  }
  function picked(k,l) {
    endSearch();q=k;r=l;
    showScore();
  }
  ask.onchange=()=>picked(+ask.value,+second.value);
  second.onchange=ask.onchange;
  $("#seven").onclick=()=>picked(7,0);
  finder.onclick=()=>{
    if(search!==null){endSearch();return;}
    if(reduced.matches) {
      const step=Array.from({length:LIMIT},(_,i)=>i+1).find(k=>sweep([k]).solved===SIZES.length);
      q=step;r=0;showScore(true);
      return;
    }
    q=0;r=0;
    finder.textContent=t("Stop search","停止搜索");
    finder.setAttribute("aria-pressed","true");
    readout.setAttribute("aria-live","off");
    const next=()=>{
      q++;
      showScore();
      if(trial.solved===trial.tested||q===LIMIT) {
        endSearch();showScore(true);return;
      }
      search=setTimeout(next,250);
    };
    next();
  };
  function showCount(which,s,other) {
    const target=$(which);
    const text=comma(s);
    const rest=comma(other);
    let i=0;
    while(i<text.length && text[i]===rest[i])i++;
    target.replaceChildren(text.slice(0,i));
    if(i<text.length) {
      const mark=node("mark");
      mark.textContent=text.slice(i);
      target.append(mark);
    }
  }
  function compare() {
    const k=+at.value,m=example.splitAt;
    const [a,b]=k===m?example.splitCounts:[example.tiedCounts[k],example.tiedCounts[k]];
    put("#focus-length",k);
    showCount("#read-a",a,b);
    showCount("#read-b",b,a);
    $("#trial").dataset.split=String(k===m);
    $("#earlier").disabled=k===0;$("#later").disabled=k===m;
    put("#gap",k===m?t("The first difference. A has exactly two extra returns.",
      "第一次出现差异。A 恰好多两种走法。"):k<=bound?
      t("Tie. This length is within your test.","平局。这个步数在你的测试范围内。"):
      t("Still tied, even beyond your limit.","超过上限，仍然打平。"));
    for(const [j,e] of [...$("#timeline").children].entries())e.classList.toggle("selected",j===k);
    put("#horizon-copy","");
    setLink();
  }
  function countPiles() {
    const s=+slots.value;
    const row=binRows[s];
    put("#slot-count",s);
    for(let i=0;i<3;i++)put("#pile-"+i,comma(row[i]));
    $("#next-slot").disabled=s===example.splitAt;
    put("#pile-gap",t("Remainder 1 minus remainder 2 = ","余 1 的个数减去余 2 的个数 = ")+String(row[1]-row[2]).replace("-","−")+
      (s===example.splitAt?t(". One extra per sign, two in total.","。每个符号方向多一条，一共多两条。"):""));
    for(const [i,b] of [...$("#cycle").children].entries())b.setAttribute("aria-pressed",String(i===s%6));
    setLink();
  }
  function buildExample(initial=false) {
    if(!initial)endSearch();
    example=horizon(bound);
    const m=example.splitAt;
    binRows=piles(m);
    if(binRows[m].slice(1).some((v,i)=>String(2n*v)!==example.splitCounts[i]))throw Error("subset mismatch");
    limit.value=bound;at.max=m;slots.max=m;
    at.value=initial?int("at",bound,0,m):bound;
    slots.value=initial?int("slots",m,0,m):m;
    put("#cap",bound);
    put("#edge",t("First split at ","首次分开在第 ")+m+t(""," 步"));
    put("#rule",t("Two clocks with "+example.n+" marks. Every length from 0 to "+bound+" ties.",
      "两只钟都有 "+example.n+" 格。从 0 到 "+bound+" 步，每次都打平。"));
    put("#jump-a","A  ±1, ±"+(m-1));
    put("#jump-b","B  ±1, ±"+(m+1));
    const ticks=$("#timeline");ticks.replaceChildren();
    for(let k=0;k<=m;k++)ticks.append(node("i",k===m?"different":k>bound?"past":"inside"));
    put("#at-boundary",t("Go to m = ","看 m = ")+m);
    compare();countPiles();
  }
  $("#outlast").onclick=()=>{
    endSearch();
    bound=Math.max(q,r);buildExample();
    setLink("#horizon");
    limit.focus({preventScroll:true});
    $("#horizon").scrollIntoView({block:"start"});
  };
  limit.oninput=()=>{bound=+limit.value;buildExample();};
  for(const b of all("[data-cap]"))b.onclick=()=>{bound=+b.dataset.cap;buildExample();};
  at.oninput=compare;
  const go=k=>{at.value=k;compare();};
  $("#earlier").onclick=()=>go(+at.value-1);
  $("#later").onclick=()=>go(+at.value+1);
  $("#at-limit").onclick=()=>go(bound);
  $("#last-tie").onclick=()=>go(example.splitAt-1);
  $("#split").onclick=()=>go(example.splitAt);
  for(const [i,d] of [0,1,1,0,-1,-1].entries()) {
    const b=node("button");
    const x=node("small"),y=node("b");
    x.textContent=t("mod 6 = ","余 ")+i;
    const hint=node("span","sr");
    hint.textContent=t(". Show "+i+" positions.","。查看 "+i+" 个位置。");
    y.textContent=d<0?"−1":d>0?"+1":"0";
    b.append(x,y,hint);b.onclick=()=>{slots.value=i;countPiles();};
    $("#cycle").append(b);
  }
  slots.oninput=countPiles;
  $("#next-slot").onclick=()=>{slots.stepUp();countPiles();};
  $("#at-boundary").onclick=()=>{slots.value=example.splitAt;countPiles();};
  $("#save-sweep").onclick=()=>{endSearch();download(trial,"sweep.json");};
  $("#save-horizon").onclick=()=>download(example,"horizon.json");
  for(const b of all("[data-copy-panel]"))b.onclick=async()=>{
    endSearch();
    const id=b.dataset.copyPanel;
    setLink("#"+id);
    const url=share();
    try {
      await navigator.clipboard.writeText(url);
      put("#"+id+"-copy",t("Link copied","已复制链接"));
    }catch{put("#"+id+"-copy",url);}
  };
  window.addEventListener("pagehide",endSearch);
  buildExample(true);
  showScore();
  document.documentElement.classList.add("interactive");
})();
