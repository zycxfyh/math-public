(() => {
  "use strict";
  const {t,$,int,update,download,params}=UI;
  const {family,probe,plan,buckets,LIMIT,SIZES}=ClockDetective;
  const board=$("#board"), size=$("#size"), ask=$("#ask"), extra=$("#extra");
  const ident=p=>"("+p.join(", ")+")";
  const jumps=([a,b])=>"±"+a+"   ±"+b;
  const fmt=x=>BigInt(x).toLocaleString("en-US");
  const join=xs=>xs.map(fmt).join(" · ");
  const steps=ks=>ks.join(t(" and "," 和 "));
  const label=n=>t(n+" marks",n+" 格");
  const buttons=[], values=[];
  let n=int("n",21,9,51), first=int("k",6,1,LIMIT), second=int("l",0,1,LIMIT);
  if(!SIZES.includes(n)) n=21;
  if(first===second) second=0;
  let record, rows, previous=0, saved=null;
  const el=(type,text="")=>{const x=document.createElement(type);x.textContent=text;return x;};
  const groupName=ks=>t("Lengths "+steps(ks),"问 "+steps(ks)+" 步");

  function draw(svg,pair) {
    const coord=i=>[124+111*Math.sin(2*Math.PI*i/n),124-111*Math.cos(2*Math.PI*i/n)];
    svg.replaceChildren();
    svg.setAttribute("aria-label",label(n)+" · "+jumps(pair));
    const path=(type,props,cls)=>{
      const obj=document.createElementNS("http://www.w3.org/2000/svg",type);
      for(const [k,v] of Object.entries(props))obj.setAttribute(k,v);
      obj.setAttribute("class",cls);
      svg.append(obj);
    };
    for(const j of pair) {
      let d="";
      for(let i=0;i<n;i++)d+="M"+coord(i).join(" ")+"L"+coord(i+j).join(" ");
      path("path",{d},"edges");
    }
    let start="";
    for(const a of pair) for(const x of [a,-a])start+="M"+coord(0).join(" ")+"L"+coord(x).join(" ");
    path("path",{d:start},"starts");
    for(let i=0;i<n;i++) {
      const [cx,cy]=coord(i);
      const hi=pair.includes(i)||pair.includes(n-i);
      path("circle",{cx,cy,r:i===0?6:hi?4.5:n<30?3.4:2.4},i===0?"zero":"dot");
    }
  }
  function setFace(side,p,counts) {
    $("#pair-"+side).textContent=jumps(p);
    draw($("#face-"+side),p);
    const out=$("#count-"+side);
    out.replaceChildren(...counts.map(c=>el("span",fmt(c))));
    out.dataset.long=String(counts.some(c=>c.length>9));
    const extra=el("div");
    extra.className="side-"+side;
    extra.append(el("b",jumps(p)));
    const numbers=el("div");
    counts.forEach((x,i)=>numbers.append(el("span","k="+record.steps[i]+"   "+fmt(x))));
    extra.append(numbers);
    $("#wide-counts").append(extra);
    if(counts.some(c=>c.length>7)) board.classList.add("wide");
  }
  // When there is no collision, show the two closest answer vectors
  // in the sum of absolute differences, with lexicographic tie breaking.
  function closest(readings) {
    let best=null, pair;
    for(let i=0;i<readings.length;i++) for(let j=i+1;j<readings.length;j++) {
      const a=readings[i],b=readings[j];
      const distance=a.counts.reduce((total,c,k)=>{
        const diff=BigInt(c)-BigInt(b.counts[k]);
        return total+(diff<0n?-diff:diff);
      },0n);
      if(best===null||distance<best){best=distance;pair=[a,b];}
    }
    return pair;
  }
  function description() {
    const {classes,groups,steps:ks,witness:w,pairs}=record;
    $("#stat").textContent=t(groups+" groups / "+classes+" types",groups+" 组 / "+classes+" 类");
    $("#center-title").textContent=groupName(ks);
    $("#signal").textContent=w?"=":"≠";
    $("#kind").textContent=w?t("A collision","撞号了"):t("Closest pair","最接近的一对");
    board.dataset.solved=String(!w);
    const split=$("#split");
    split.hidden=!w;
    $("#try-split").hidden=true;
    $("#wide-counts").replaceChildren();
    board.classList.remove("wide");
    if(w) {
      setFace("left",w.left,w.same);
      setFace("right",w.right,w.same);
      $("#answer").textContent=t("They give the same answer. What is the first length that tells these two apart?",
        "它们报出了相同的数。你猜，问几步能第一次分清这两只钟？");
      split.textContent=t("Show the first difference","揭晓首次分歧");
      split.setAttribute("aria-expanded","false");
    } else {
      const [a,b]=closest(record.readings);
      setFace("left",a.jumps,a.counts);setFace("right",b.jumps,b.counts);
      $("#answer").textContent=t("Success. All "+classes+" types give distinct answers across "+pairs+" pairs of jump sizes.",
        "认全了。"+pairs+" 种步长组合归成 "+classes+" 类，每类的回答都不同。");
    }
    $("#bar-label").textContent=t("Full height = "+classes+" types","满格代表 "+classes+" 类");
  }
  function updateBar() {
    const label=record.steps;
    for(let i=0;i<LIMIT;i++) {
      const k=i+1,g=values[i],b=buttons[i],active=label.includes(k);
      const text=t(k+" steps, "+g+" groups out of "+rows.length,k+" 步，"+rows.length+" 类分成 "+g+" 组");
      b.removeAttribute("aria-label");
      b.title=text;
      b.style.setProperty("--h",100*g/rows.length+"%");
      b.setAttribute("aria-pressed",String(active));
      b.querySelector("b").textContent=g;
      b.querySelector(".sr").textContent=t(" groups for "+rows.length+" types at length ", " 组，共 "+rows.length+" 类，步数为 ");
    }
  }
  function groupList() {
    const out=$("#groups");
    out.replaceChildren();
    for(const group of buckets(rows,record.steps).values()) {
      const item=el("div");
      item.className="dt-group";
      const number=el("strong",join(record.steps.map(k=>group[0].counts[k])));
      item.append(number);
      const box=el("div");
      for(const row of group) {
        const details=el("details");
        const text=ident(row.jumps)+"  × "+row.members.length;
        details.append(el("summary",text));
        for(const {pair,factor} of row.members) {
          const b=el("button",ident(pair)+" × "+factor+" → "+ident(row.jumps));
          b.addEventListener("click",()=>{
            $("#rename").value=pair.join();
            rename();
            $("#rename").focus();
            $("#rename").scrollIntoView({block:"center"});
          });
          details.append(b);
        }
        box.append(details);
      }
      item.append(box);
      if(group.length>1)item.classList.add("collision");
      out.append(item);
    }
  }
  function rename() {
    const [p,r]=saved.get($("#rename").value);
    draw($("#from"),p.pair);draw($("#to"),r);
    $("#factor").textContent="× "+p.factor;
    const image=p.pair.map(x=>{const y=x*p.factor%n;return y>n/2?y-n:y;});
    $("#renamed").textContent=ident(p.pair)+" × "+p.factor+" ≡ "+ident(image)+" (mod "+n+")  →  "+jumps(r);
  }
  function resetFamily() {
    rows=family(n);
    previous=n;
    for(let i=1;i<=LIMIT;i++)values[i-1]=buckets(rows,[i]).size;
    const sel=$("#rename");
    sel.replaceChildren(); saved=new Map();
    for(const row of rows) for(const member of row.members) {
      const v=member.pair.join();
      saved.set(v,[member,row.jumps]);
      sel.append(new Option(ident(member.pair),v));
    }
    sel.value=n===21?"2,9":[...saved.keys()][1];
    rename();
  }
  function run(reason="") {
    if(previous!==n) resetFamily();
    if(first===second)second=0;
    size.value=n;ask.value=first;extra.value=second;
    for(const o of extra.options)o.disabled=Number(o.value)===first;
    record=probe(n,second?[first,second]:[first]);
    $("#test-sizes").href="beyond"+(UI.zh?".zh.html":".html")+"?k="+first+(second?"&l="+second:"")+"#sweep";
    description();
    updateBar();
    groupList();
    $("#reason").textContent=reason||t("Start with 21 marks. Can every type give a different answer?",
      "先试 21 格。能让每一类都报出不同的数吗？");
    if(!reason&&(n!==21||first!==6||second))$("#reason").textContent=t("Try another length or add a question. Answers are shown in increasing order of length.",
      "换个步数，或再加一问。两项读数按步数从小到大排列。");
    $("#copied").textContent="";
    for(const k of [...params.keys()])if(!["n","k","l"].includes(k))params.delete(k);
    update({n,k:first,l:second||null});
  }
  function askPlan(budget) {
    const {steps:ks,rejected}=plan(n,budget);
    [first,second=0]=ks;
    run(t("Checked "+rejected+" earlier choices. Best with up to "+budget+": "+steps(ks)+".",
      "已排除排序更早的 "+rejected+" 种问法。最多问 "+budget+" 次时，最优选择是 "+steps(ks)+" 步。"));
  }
  function jump(ks) {
    [first,second=0]=ks;
    run();
    ask.focus({preventScroll:true});
    board.scrollIntoView({block:"nearest"});
  }
  for(let k=1;k<=LIMIT;k++) {
    const b=el("button");
    const note=el("span");
    note.className="sr";
    b.append(el("b"),note,el("i"),el("span",k));
    b.addEventListener("click",()=>jump([k]));
    buttons.push(b);
    $("#bars").append(b);
  }
  size.addEventListener("change",()=>{n=+size.value;run()});
  ask.addEventListener("change",()=>{first=+ask.value;run()});
  extra.addEventListener("change",()=>{second=+extra.value;run()});
  $("#rename").addEventListener("change",rename);
  $("#one").addEventListener("click",()=>askPlan(1));
  $("#two").addEventListener("click",()=>askPlan(2));
  $("#split").addEventListener("click",()=>{
    if(!$("#try-split").hidden) {description();return;}
    const w=record.witness;
    $("#answer").textContent=t(
      "First difference at length "+w.splitAt+". The answers are "+w.splitCounts.map(fmt).join(" and ")+". Does that separate all types?",
      "它们第一次分开是在 "+w.splitAt+" 步，分别报 "+w.splitCounts.map(fmt).join(" 和 ")+"。这一步也能认全其他钟吗？");
    $("#split").textContent=t("Hide","收起");
    $("#split").setAttribute("aria-expanded","true");
    $("#try-split").textContent=t("Try "+w.splitAt+" alone","单独问 "+w.splitAt+" 步");
    $("#try-split").hidden=false;
  });
  $("#try-split").addEventListener("click",()=>jump([record.witness.splitAt]));
  for(const b of UI.all(".dt-try")) b.addEventListener("click",()=>{
    const [m,...ks]=b.dataset.case.split(",").map(Number);
    n=m;jump(ks);
  });
  $("#download").addEventListener("click",()=>download(record,"clocks.json"));
  $("#share").addEventListener("click",async()=>{
    update({},"#board");
    const url=UI.share();
    try {
      await navigator.clipboard.writeText(url);
      $("#copied").textContent=t("Link copied","链接已复制");
    } catch {$("#copied").textContent=url;}
  });
  run();
  document.documentElement.classList.add("interactive");
})();
