(() => {
  "use strict";
  const {$,all,t,params,zh,share,update,download}=UI;
  const {levels,point,bits,pop,code,explain,byBoard,orbits,state,hint,record}=LightBoard;
  const set=(s,x)=>{$(s).textContent=x;};
  const pos=(u,v)=>[1,0,2,3][u]+4*[2,0,1,3][v];
  const order=Array.from({length:16},(_,i)=>pos(i%4,i>>2));
  const cells=[],log=[],end=zh?".zh.html":".html";
  const name=c=>c==="a"?t("mint","青色"):t("amber","橙色");
  const num=i=>i.toString(2).padStart(4,"0");
  const maskArg=k=>/^[\da-fA-F]{4}$/.test(params.get(k))?parseInt(params.get(k),16):null;
  const button=(label,f)=>{
    const e=document.createElement("button");
    e.textContent=label;e.type="button";e.onclick=f;return e;
  };
  const baseProof=$("#proof-line").href;
  const lines=new Map();
  $("#source code").textContent.split("\n").forEach((line,i)=>{
    const m=line.match(/^theorem board_([\da-f]{4}) /);
    if(m)lines.set(m[1],i+1);
  });
  const colors=["a","b"];
  const first=levels[0],start=(1<<2)|(1<<4);
  const pristine=()=>r.s===first&&r.a===start&&!r.b;
  const ready=()=>r.s===first&&r.a===(start|(1<<6));
  let r,active=params.get("turn")==="b"?"b":"a",note="",recommended=-1;
  let invalid=false;
  try {
    for(const key of ["mask","a","b"])if(params.has(key)&&maskArg(key)===null)throw RangeError("bad link");
    const board=maskArg("mask")??first;
    r=state(board,maskArg("a")??(!params.has("b")&&board===first?start:0),maskArg("b")??0);
  } catch {
    invalid=true;r=state(first,start);active="a";
  }
  for(const k of [...params.keys()])params.delete(k);

  function sync(hash=UI.hash) {
    update({mask:code(r.s),a:code(r.a),b:code(r.b),turn:active==="b"?"b":null},hash);
  }
  function choose(c) {
    active=c;
    for(const k of colors)$("#set-"+k).setAttribute("aria-pressed",String(c===k));
    $("#lamps").dataset.turn=c;
    sync();
  }
  function resetTip() {
    recommended=-1;note="";
    set("#gl-status","");
    for(const e of cells)e.classList.remove("suggest");
  }
  function select(c) {
    resetTip();choose(c);feedback();
  }
  function remember() {
    log.push([r,active]);
    if(log.length>100)log.shift();
  }
  function pin(i) {
    resetTip();
    const bit=1<<i;
    const existing=(r.a&bit)?"a":(r.b&bit)?"b":null;
    const side=existing||active;
    if(!(r.s&bit)) {
      note=t("Only gold rings can take a pin.","只有带金边的目标灯能插钉。");feedback();return;
    }
    if(!existing&&pop[r[side]]>=4) {
      note=t("All four "+name(side)+" pins are in use. Take one out first.",
        name(side)+"的四枚钉子已用完。先取下一枚。");feedback();return;
    }
    remember();
    r=state(r.s,r.a^(side==="a"?bit:0),r.b^(side==="b"?bit:0));
    if(ready()&&!r.b&&!existing)active="b";
    draw();
  }

  // The two Gray codes put the introductory squares next to one another.
  // The numbers, not distances on this projection, determine every rule.
  for(const [j,i] of order.entries()) {
    const tile=button("",()=>pin(i));
    const lamp=document.createElement("span"),id=document.createElement("b");
    id.textContent=i;lamp.append(id);tile.append(lamp);
    tile.dataset.lamp=i;
    tile.addEventListener("keydown",event=>{
      let x=j%4,y=j>>2;
      if(event.key==="ArrowUp")y--;
      else if(event.key==="ArrowDown")y++;
      else if(event.key==="ArrowLeft")x--;
      else if(event.key==="ArrowRight")x++;
      else return;
      event.preventDefault();cells[pos((x+4)%4,(y+4)%4)].focus();
    });
    cells[i]=tile;$("#lamps").append(tile);
  }

  function drawLamp(i) {
    const el=cells[i],hit=m=>!!(m&(1<<i));
    const colour=hit(r.shared)?"ab":hit(r.x)?"a":hit(r.y)?"b":"";
    const pin=hit(r.a)?"a":hit(r.b)?"b":"";
    const names=[String(i),hit(r.s)?t("target","目标灯"):t("keep dark","应熄灭")];
    el.className=hit(r.s)?"goal":"outside";
    el.dataset.lit=colour;
    el.dataset.pin=pin;
    if(colour)names.push(colour==="ab"?t("two colours","双色"):name(colour));
    if(pin)names.push(t("pinned ","手动插钉 ")+name(pin));
    else if(colour)names.push(t("automatic","自动亮起"));
    if(hit(r.spill))el.classList.add("error");
    el.setAttribute("aria-pressed",String(!!pin));
    el.setAttribute("aria-label",names.join(zh?"，":", "));
    el.title=i+" · "+num(i);
  }
  function svgPath(d,cls) {
    const e=document.createElementNS("http://www.w3.org/2000/svg","path");
    e.setAttribute("d",d);e.setAttribute("class",cls);
    $("#beams").append(e);
  }
  function beam(c,{x,y,z,out},index) {
    const spot=i=>{
      const j=order.indexOf(i);
      return (j%4*100+50)+" "+((j>>2)*100+50);
    };
    const cls="tone-"+c;
    if(index<5)svgPath("M"+[x,z,y,out].map(spot).join("L")+"Z",cls+" gleam");
    svgPath("M"+[x,z,y].map(spot).join("L"),cls);
    svgPath("M"+[x,out,y].map(spot).join("L"),cls+" dotted");
  }
  function equation(c,{x,y,z,out},key) {
    for(const [j,btn] of all("#ray-list button").entries())btn.setAttribute("aria-pressed",String(key===j));
    const box=$("#identity");box.replaceChildren();box.dataset.c=c;
    const sum=point(x).map((v,i)=>v+point(y)[i]).reverse();
    for(const [a,b] of [[x,y],[z,out]]) {
      const table=document.createElement("div");
      for(const [label,digits] of [[""+a,num(a)],["+ "+b,num(b)],["=",sum]]) {
        const row=document.createElement("div");
        for(const word of [label,...digits]) {
          const item=document.createElement("span");item.textContent=word;row.append(item);
        }
        table.append(row);
      }
      box.append(table);
    }
    set("#why-lit",t("On "+name(c)+", lamps "+x+" and "+y+" sit opposite. Lamp "+z+" forces its partner "+out+".",
      name(c)+"的 "+x+" 和 "+y+" 在一条对角线上。另一条的一个端点是 "+z+"，所以 "+out+" 一定会亮。"));
  }
  function showRays() {
    $("#beams").replaceChildren();$("#ray-list").replaceChildren();
    const rows=colors.flatMap(c=>explain(r[c]).map(rule=>[c,rule]));
    $("#addition").hidden=!rows.length;
    $("#no-ray").hidden=!!rows.length;
    if(!rows.length)set("#no-ray",pristine()?t("Pin 6 in mint. Which lamp will follow?",
      "试着在 6 号插一枚青色钉。还有哪盏灯会跟着亮？"):t("No automatic light yet. Try three corners in one colour.","还没有自动亮起的灯。试着用同色点出三个角。"));
    rows.forEach(([c,rule],j)=>{
      beam(c,rule,j);
      const label=name(c)+" → "+rule.out;
      const b=button(label,()=>equation(c,rule,j));
      b.dataset.c=c;
      $("#ray-list").append(b);
    });
    $("#ray-list").hidden=!rows.length;
    if(rows.length)equation(...rows.at(-1),rows.length-1);
  }
  function feedback() {
    const n=pop[r.s],common=pop[r.shared];
    const fmt=bits(r.shared).join(zh?"、":", ");
    set("#progress",(n-pop[r.missing])+" / "+n+t(" lit"," 亮起"));
    set("#share-count",common+t(" shared"," 双色"));
    set("#surplus",r.spill?pop[r.spill]+t(" extra"," 多亮"):"");
    let headline=t("Place a "+name(active)+" pin.", "放一枚"+name(active)+"光钉");
    let detail=t("Tap a gold ring. Tap a pin again to remove it.", "选一盏带金边的灯。再点一次可取下光钉。");
    if(r.bonus) {
      headline=t("Solved with the bonus!","过关，还拿到了加分！");
      detail=t("Both colours reached "+fmt+" without a pin. See the additions below.",
        fmt+" 号灯没有插钉，却被两种颜色同时点亮了。往下看它们是怎么亮的。");
    } else if(r.solved) {
      headline=t("Solved. Can you get the bonus?", "过关。再试一个加分挑战？");
      detail=t("Find a way to leave "+fmt+" unpinned and still glowing in both colours.",
        "想个办法，不给 "+fmt+" 插钉，仍让它亮起两种颜色。");
    } else if(r.spill) {
      headline=t("A light escaped the target.","有灯亮在了目标外。");
      detail=t("The red crosses mark extra lamps. Undo a move or inspect the additions below.",
        "红叉标出了不该亮的灯。可以撤销一步，或往下查是哪三个角点亮了它。");
    } else if(pristine()&&active==="a") {
      headline=t("What if you pin 6?", "点一下 6，会发生什么？");
      detail=t("Two mint pins are in. Try a third at 6 and watch 0.", "已经插好两枚青色钉。试试把第三枚放在 6，留意 0 号灯。");
    } else if(ready()&&!r.b) {
      headline=t("Lamp 0 lit itself.", "0 号灯自己亮了。");
      detail=t("Now try the other three gold rings in amber. Leave 0 alone.",
        "现在换橙色，试试剩下三盏没亮的灯。先别碰 0。");
    } else if(common)detail=t("Shared lamps "+fmt+" count once towards your target.","双色灯 "+fmt+" 在总数里只算一次。");
    set("#state",headline);set("#tip",note||detail);
    $("#forward").hidden=!r.solved||byBoard.get(r.s).index===levels.length-1;
    $("#hint").disabled=r.bonus;
    $("#undo").disabled=!log.length;
    $("#clear").disabled=!(r.a|r.b);
    $("#board").dataset.result=r.solved?"win":r.spill?"extra":"play";
    if(recommended>=0)cells[recommended].classList.add("suggest");
  }
  function draw() {
    resetTip();
    const {index,variant}=byBoard.get(r.s);
    set("#stage",t("Puzzle ","第 ")+String(index+1).padStart(2,"0")+" / 18"+t(""," 题"));
    set("#board-code",code(r.s)+" · "+(variant+1)+" / "+orbits[index].length);
    $("#prev-level").disabled=index===0;$("#next-level").disabled=index===levels.length-1;
    for(const el of all("[data-target]")) {
      if(el.dataset.target===code(levels[index]))el.setAttribute("aria-current","step");
      else el.removeAttribute("aria-current");
    }
    for(const c of colors)set("#stock-"+c,pop[r[c]]+" / 4");
    choose(active);
    cells.forEach((_,i)=>drawLamp(i));
    showRays();feedback();
    $("#gl-solid").href="cube"+end+"?mask="+code(r.s)+"&mode=minimum&view=3d";
    $("#proof-line").href=baseProof+"#L"+lines.get(code(levels[index]));
    const args=JSON.stringify({board:code(r.s),a:bits(r.a),b:bits(r.b)});
    set("#handoff",t("Use hint_lights with "+args+". Give me only the next reversible change and a replay link. Keep the solution hidden.",
      "请用 hint_lights 工具，参数为 "+args+"。只提示下一次可撤销的操作和重放链接，请保留完整答案。"));
  }
  function openBoard(s) {
    log.length=0;
    r=state(s,s===first?start:0);active="a";draw();sync("#board");
    $("#board").scrollIntoView({block:"start"});
  }
  function advance(delta) {
    const s=levels[byBoard.get(r.s).index+delta];
    if(s)openBoard(s);
  }
  $("#prev-level").onclick=()=>advance(-1);
  $("#forward").onclick=$("#next-level").onclick=()=>advance(1);
  $("#spin").onclick=()=>{
    remember();
    r=LightBoard.rotate(r);
    draw();sync("#board");
    set("#gl-status",t("Same puzzle, new labels. Your pins have moved with the lamps.",
      "还是同一道题。灯的编号变了，你插的钉子也一起移动了。"));
  };
  for(const el of all("[data-target]"))el.onclick=e=>{
    if(e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
    e.preventDefault();openBoard(parseInt(el.dataset.target,16));
    $("#set-a").focus({preventScroll:true});
  };
  for(const c of colors)$("#set-"+c).onclick=()=>select(c);
  $("#undo").onclick=()=>{
    if(!log.length)return;
    [r,active]=log.pop();draw();
  };
  $("#clear").onclick=()=>{
    remember();r=state(r.s);active="a";draw();
  };
  $("#hint").onclick=()=>{
    resetTip();
    const h=hint(r);
    if(h.operation==="done")return;
    choose(h.color);
    recommended=h.lamp;
    note=h.operation==="add"?t("Try a "+name(h.color)+" pin on "+h.lamp+".",
      "试着给 "+h.lamp+" 号灯插一枚"+name(h.color)+"钉。"):
      t("Remove the "+name(h.color)+" pin at "+h.lamp+".","先取下 "+h.lamp+" 号灯的"+name(h.color)+"钉。");
    feedback();
  };
  $("#download").onclick=()=>download(record(r),"lights.json");
  $("#share-board").onclick=async()=>{
    sync("#board");
    const value=share();
    try {await navigator.clipboard.writeText(value);set("#gl-status",t("Position link copied.","局面链接已复制。"));}
    catch {set("#gl-status",value);}
  };
  $("#board").addEventListener("keydown",e=>{
    if(e.altKey||e.ctrlKey||e.metaKey||e.repeat)return;
    const k=e.key.toLowerCase();
    if(colors.includes(k))select(k);
    if(k==="z")$("#undo").click();
  });
  const quiz=full=>{
    $("#little").replaceChildren();
    const seed=(1<<0)|(1<<3)|(1<<5)|(1<<6);
    const lit=full?255:LightBoard.close(seed);
    for(const i of order) {
      const dot=document.createElement("span");
      dot.textContent=i;dot.className=seed&(1<<i)?"seed":lit&(1<<i)?"auto":"";
      $("#little").append(dot);
    }
  };
  for(const b of all("[data-vote]"))b.onclick=()=>{
    const yes=b.dataset.vote==="8";quiz(true);
    set("#judge",(yes?t("Exactly. ","答对了。"):t("It takes eight. ","要亮八盏。"))+
      t("The four extra vertices must lie on that plane. Check the equation below.","另外四个顶点也必须落在这个超平面上。下方有推导。"));
  };
  quiz(false);draw();
  if(invalid)set("#gl-status",t("Invalid position. Loaded the first puzzle.","局面无效，已打开第一题。"));
  document.documentElement.classList.add("interactive");
})();
