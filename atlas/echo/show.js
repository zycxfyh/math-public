(() => {
  "use strict";
  const { $, all, t, params, int, update, download } = UI;
  const { MAX, counts, tapes, route, mod, kinds, relations, challenge, receipt } = TwoClocks;
  const num = v => v.toLocaleString("en-US");
  const sign = x => x > 0 ? "+" + num(x) : num(x).replace("-", "−");
  const put = (s, v) => { $(s).textContent = v; };
  const note = d => d.result === "tie" ? t("Tie", "平局")
    : t(d.result + " leads by " + num(d.gap < 0n ? -d.gap : d.gap),
        d.result + " 多 " + num(d.gap < 0n ? -d.gap : d.gap) + " 种");
  const at = (v, r=112) => {
    const theta = 2 * Math.PI * v / 21;
    return [144 + r*Math.sin(theta), 144 - r*Math.cos(theta)].map(x => x.toFixed(2));
  };
  function face(jump, walk=null) {
    const ticks = Array.from({length:21}, (_,i) => i);
    const point = walk?.at(-1) ?? 0;
    const [x,y] = at(point);
    let html = '<circle cx="144" cy="144" r="111.8" class="ec-disc"/>';
    if (!walk) {
      for (const i of ticks) {
        html += `<path d="M${at(i)}L${at(i+jump)}" class="ec-edge"/>`;
      }
      // The two highlighted long chords and the short outer arcs are the
      // four actual moves from zero. Keep the other edges as a quiet trace.
      for (const s of [-1,1]) {
        html += `<path d="M${at(0)}L${at(jump*s)} M${at(0)}A112 112 0 0 ${+(s>0)} ${at(s)}" class="ec-step"/>`;
      }
    } else if (walk.length > 1) {
      html += `<polyline points="${walk.map(v => at(v)).join(" ")}" class="ec-trail"/>
        <path d="M${at(walk.at(-2))}L${at(point)}" class="ec-step"/>`;
    }
    for (const i of ticks) {
      const [u,v] = at(i), [a,b] = at(i,132);
      const active = !walk && [1,20,jump,21-jump].includes(i);
      html += `<circle cx="${u}" cy="${v}" r="${active?5.4:3.2}" class="ec-mark${active?' ec-to':''}"/>
        <text x="${a}" y="${b}" dy=".35em" class="ec-tick${active||i===point?' ec-to':''}">${i}</text>`;
    }
    html += `<circle cx="144" cy="32" r="7" class="ec-home"/>
      <circle cx="${x}" cy="${y}" r="5" class="ec-pin"/>`;
    return html;
  }

  let k = int("k", 6, 0, MAX);
  const valid = s => typeof s === "string" && s.length === k && !/[^+-]/.test(s);
  const fromURL = valid(params.get("p")) && valid(params.get("q"));
  let words = fromURL ? {p:params.get("p"),q:params.get("q")} : tapes(k);
  let path = route(words.p,words.q), timer = null, beat = null, mirror;
  const start = $("#start"), kind = $("#kind"), rule = $("#claim-rule");
  start.value = String(int("start",0,0,MAX-1));
  if (kinds.includes(params.get("kind"))) kind.value=params.get("kind");
  if (relations.includes(params.get("relation"))) rule.value=params.get("relation");
  const claim = () => challenge(Number(start.value),kind.value,rule.value);
  function sync() {
    // Export only public mathematical inputs, never arbitrary query strings.
    const c = claim(), d = tapes(k);
    const values = {k, start:c.start, kind:c.kind, relation:c.relation, ...mirror.params()};
    if (words.p !== d.p || words.q !== d.q) Object.assign(values,words);
    for (const key of [...params.keys()]) params.delete(key);
    update(values);
  }
  const label = d => `${d.steps} · A ${num(d.a)} / B ${num(d.b)} · ${note(d)}`;
  function verdict() {
    const c = claim();
    const first = c.firstFailure;
    const intro = first === null ? t("True for all those steps.", "在指定范围内始终成立。")
      : t("First exception at step " + label(counts[first]), "最早反例在第 " + first + " 步。A 有 " +
        num(counts[first].a) + " 种，B 有 " + num(counts[first].b) + " 种。");
    const checks = c.checkpoints.join(", ");
    put("#verdict",intro + t(" The first eligible steps in the theorem's regions are " + checks + ".",
      " 依下方定理，各适用区间只需核对首项 " + checks + "。"));
    $("#see-witness").hidden = first === null;
  }
  function frame(i) {
    $("#cursor").value = String(i);
    put("#frame",i + " / " + k);
    for (const key of ["a","b"]) {
      const clock = key.toUpperCase();
      const walk = path[key].slice(0,i+1), pos=walk.at(-1);
      const title = t(clock+" at "+pos,clock+" 钟在 "+pos) +
        (pos === 0 ? t(" · Home"," · 回到 0") : "");
      $("#walk-"+clock).innerHTML = face(key === "a" ? 6 : 8, walk);
      $("#walk-"+clock).setAttribute("aria-label",title);
      put("#end-"+clock,title);
    }
    for (const col of all("[data-col]")) col.classList.toggle("ec-current",Number(col.dataset.col)===i);
  }
  function stopPlay() {
    clearInterval(timer);
    timer = null;
    $("#play-route").setAttribute("aria-pressed","false");
    const paused = Number($("#cursor").value)>0 && Number($("#cursor").value)<k;
    put("#play-route",paused ? t("Resume","继续播放") : t("Play this walk","播放这条路线"));
  }
  function columns() {
    const band = $("#bands");
    band.replaceChildren();
    for (let i=0;i<k;++i) {
      const col=document.createElement("div");
      col.dataset.col=String(i+1);
      col.innerHTML=`<small>${i+1}</small><button type="button" data-side="p"></button>
        <button type="button" data-side="q"></button><span class="ec-A"></span><span class="ec-B"></span>`;
      band.append(col);
    }
  }
  function displayRoute() {
    stopPlay();
    path=route(words.p,words.q);
    put("#tape-heading", k ? t("Flip any sign","点一下，翻转任意符号") : t("The empty walk","空走法"));
    $("#play-route").disabled = $("#rewind").disabled = $("#cursor").disabled = !k;
    $("#cursor").max=String(k);
    for (const [i,col] of all("[data-col]").entries()) {
      for (const key of ["p","q"]) {
        const button=col.querySelector(`[data-side="${key}"]`);
        const plus = words[key][i] === "+";
        button.textContent = key.toUpperCase()+" "+(plus ? "+" : "−");
        button.setAttribute("aria-label",t("Flip sign ","翻转第 "+(i+1)+" 列 ")+
          key.toUpperCase() + t(" at step "+(i+1)+", now ","，当前") +
          (plus ? t("plus","为正") : t("minus","为负")));
      }
      col.querySelector(".ec-A").textContent = "A "+sign(path.da[i]);
      col.querySelector(".ec-B").textContent = "B "+sign(path.db[i]);
    }
    put("#routes","A   "+path.a.join(" → ")+"\nB   "+path.b.join(" → "));
    frame(k);
    put("#play-route",t("Play this walk","播放这条路线"));
    put("#endpoints",`P = ${path.x}    Q = ${path.y} · ${t("Final marks","最终位置")}   A ${path.a[k]} / B ${path.b[k]}`);
  }
  function split(d) {
    put("#bucket-title",t("All second rows at step ","第 ")+k+t(""," 步的所有第二行"));
    $("#buckets").innerHTML = d.q.map((count,r) =>
      `<div><span>Q ≡ ${r} (mod 3)</span><strong>${num(count)}</strong></div>`).join("");
    const rows=d.groups.map(g =>
      `<tr><th scope="row">${sign(g.p)}</th><td>${num(g.copies)}</td>
        <td>${g.target}</td><td>${num(g.left)}</td><td>${num(g.right)}</td><td>${sign(g.gap)}</td></tr>`).join("");
    $("#fibres").innerHTML = d.groups.length ?
      `<table><caption>${t("First rows with P divisible by 7. B always takes pile 0.","P 能被 7 整除的第一行。B 固定取第 0 堆。")}</caption>
      <thead><tr>${["P",t("Rows","行数"),t("A pile","A 取堆"),"A","B","A − B"].map(x=>'<th scope="col">'+x+'</th>').join("")}</tr></thead>
      <tbody>${rows}</tbody></table>` : "";
    if (!d.groups.length) {
      put("#explain",t("No eligible P. Neither clock can return.","没有符合条件的 P，两只钟都无法回返。"));
    } else {
      const g = d.groups.find(v=>v.gap!==0n) ?? d.groups[0];
      put("#explain",t("For P = ","当 P = ")+g.p+t(", multiply rows by the selected pile. "," 时，用行数乘以对应堆的大小。")+
        `A  ${num(g.copies)} × ${num(d.q[g.target])} = ${num(g.left)}    ·    B  ${num(g.copies)} × ${num(d.q[0])} = ${num(g.right)}`);
    }
  }

  function render(guess=null) {
    const d=counts[k];
    put("#k-label",t("Step "+k,"第 "+k+" 步"));
    put("#relation",d.result==="tie" ? "=" : d.result==="A" ? ">" : "<");
    put("#margin",d.gap===0n ? t("Tie","平局") : "Δ "+sign(d.gap));
    put("#returns-A",num(d.a));
    put("#returns-B",num(d.b));
    for (const x of all(".ec-face")) x.classList.toggle("ec-big",k>=18);
    put("#steps",k);
    $("#length").value=String(k);
    $("#prev-k").disabled=k===0;
    $("#next-k").disabled=k===MAX;
    for (const button of all("[data-k]")) button.setAttribute("aria-pressed",String(+button.dataset.k===k));
    $("#vote").hidden=k===MAX;
    put("#predict",t("Your call for step "+(k+1)+"?","猜猜第 "+(k+1)+" 步呢？"));
    let prompt=t("Every length from 0 to 6 gives the same count.","从 0 到 6 步，两边的回返数都一样。");
    if (k===7) prompt=t("Only two apart. Will the lead last?","只差两种。这点优势能维持到下一步吗？");
    if (k===8) prompt=t("Back to a tie. What about every even step?","又打平了。所有偶数步都一样吗？");
    if (k>8 && k<14) prompt=t("Check the next even step.","再试下一个偶数步。");
    if (k>=14) prompt=t("Try changing the parity of the length.","改变步数的奇偶，看看领先者会不会换边。");
    if (k===14) prompt=t("Now B leads by exactly two. Why two again?","轮到 B 反超了。怎么又只差两种？");
    const prefix = guess ? (guess===d.result ? t("You called it. ","猜中了！") : t("A surprise. ","结果出乎预料。")) : "";
    put("#answer",prefix + prompt);
    put("#total",t("Each clock has "+num(d.words)+" possible walks of length "+k+". The bold lines show the four first moves.",
      "走 "+k+" 步，每只钟共有 "+num(d.words)+" 种走法。粗线标出从 0 起步的四个方向。"));
    columns();
    displayRoute();
    split(d);
    sync();
  }
  function setK(n, guess=null) {
    stopSound();
    k=n;
    words=tapes(k);
    render(guess);
  }
  function stopSound() {
    if (beat) {
      clearInterval(beat.timer);
      if (beat.audio) void beat.audio.close().catch(()=>{});
    }
    beat = null;
    put("#listen",t("♪ Listen to steps 1–16","♪ 听前 16 步"));
    $("#listen").setAttribute("aria-pressed","false");
    for (const el of all("#notes .ec-now")) el.classList.remove("ec-now");
  }
  async function listen() {
    if (beat) { stopSound(); return; }
    stopPlay();
    $("#score").hidden=false;
    const track = counts.slice(1,17);
    $("#notes").innerHTML = track.map(d=>`<button type="button" data-tone="${d.steps}" aria-label="${label(d)}"><small>${d.steps}</small>${d.result==="tie"?"=":d.result==="A"?"A ↑":"B ↓"}</button>`).join("");
    put("#sound-status","");
    const seq=beat={};
    put("#listen",t("Stop","停止"));
    $("#listen").setAttribute("aria-pressed","true");
    try {
      const ctx=seq.audio=new AudioContext();
      await ctx.resume();
      if (seq !== beat) return;
      // These are categorical earcons. The size of the gap is never a pitch.
      for (const [i,d] of track.entries()) {
        const notes={A:[330,495],B:[495,330],tie:[392,392]}[d.result];
        for (const [j,hz] of notes.entries()) {
          const at=ctx.currentTime+0.04+i*.5+j*.19;
          const oscillator=ctx.createOscillator(), gain=ctx.createGain();
          oscillator.frequency.value=hz;
          gain.gain.setValueAtTime(0,at);
          gain.gain.linearRampToValueAtTime(.07,at+.015);
          gain.gain.exponentialRampToValueAtTime(.0001,at+.16);
          oscillator.connect(gain).connect(ctx.destination);
          oscillator.start(at);
          oscillator.stop(at+.17);
        }
      }
    } catch {
      put("#sound-status",t("Audio unavailable. Follow the symbols below.","无法播放声音，可按上方符号阅读。"));
    }
    if (seq !== beat) return;
    const buttons=all("[data-tone]");
    let index=0;
    const next=()=>{
      if (index===buttons.length) { stopSound(); return; }
      buttons.forEach((btn,i)=>btn.classList.toggle("ec-now",index===i));
      ++index;
    };
    next();
    seq.timer=setInterval(next,500);
  }
  function goToClocks(n) {
    setK(n);
    $("#length").focus({preventScroll:true});
    $("#compare").scrollIntoView({block:"start"});
  }
  function init() {
    $("#face-A").innerHTML=face(6);
    $("#face-B").innerHTML=face(8);
    $("#prev-k").onclick=()=>setK(k-1);
    $("#next-k").onclick=()=>setK(k+1);
    $("#length").oninput=e=>setK(Number(e.target.value));
    for (const b of all("[data-k]")) b.onclick=()=>setK(Number(b.dataset.k));
    for (const b of all("[data-pick]")) b.onclick=()=>{
      if (k<MAX) setK(k+1,b.dataset.pick);
      if (k===MAX) $("#length").focus();
    };
    for (const b of all("[data-demo]")) b.onclick=()=>setK(Number(b.dataset.demo));
    $("#rewind").onclick=()=>{ words=tapes(k); displayRoute(); sync(); };
    $("#bands").onclick=e=>{
      const button=e.target.closest("[data-side]");
      if (!button) return;
      const pos=Number(button.parentElement.dataset.col)-1, key=button.dataset.side;
      const old=words[key];
      words[key]=old.slice(0,pos)+(old[pos]==="+"?"-":"+")+old.slice(pos+1);
      displayRoute();
      sync();
    };
    $("#play-route").onclick=()=>{
      if (timer) { stopPlay(); return; }
      stopSound();
      let i=Number($("#cursor").value);
      if (i>=k) i=0;
      frame(i);
      put("#play-route",t("Pause","暂停"));
      $("#play-route").setAttribute("aria-pressed","true");
      timer=setInterval(()=>{ frame(++i); if (i>=k) stopPlay(); },440);
    };
    $("#cursor").oninput=e=>{frame(Number(e.target.value));stopPlay();};
    $("#listen").onclick=listen;
    $("#notes").onclick=e=>{
      const button=e.target.closest("[data-tone]");
      if (button) goToClocks(Number(button.dataset.tone));
    };
    document.addEventListener("visibilitychange",()=>{
      if (document.hidden) {stopPlay(); stopSound();}
    });
    for (const s of [start,kind,rule]) s.onchange=()=>{
      put("#verdict","");
      $("#see-witness").hidden=true;
      sync();
    };
    $("#claim").onsubmit=e=>{e.preventDefault();verdict();sync();};
    $("#see-witness").onclick=()=>{
      const n=claim().firstFailure;
      if (n!==null) goToClocks(n);
    };
    $("#download").onclick=()=>download(receipt(k,words.p,words.q,claim(),mirror.params()),"receipt.json");
    $("#share").onclick=async()=>{
      sync();
      const slug=location.pathname.split("/").pop();
      const uri=new URL(slug,"https://zycxfyh.github.io/math-public/");
      uri.search=params.toString();
      uri.hash="challenge";
      let target=uri.href;
      if (location.protocol==="file:") target=slug+uri.search+uri.hash;
      try {
        await navigator.clipboard.writeText(target);
        put("#copy-state",t("Copied.","已复制。"));
      } catch { put("#copy-state",target); }
    };
    if (location.protocol==="file:") put("#share",t("Copy replay parameters","复制本地重放参数"));
    mirror=createClockMirror(sync,(p,q)=>{
      stopSound();
      words={p,q};
      k=p.length;
      render();
      $("#play-route").focus({preventScroll:true});
      $("#tapes").scrollIntoView({block:"start"});
    });
    const guessed = ["A","B","tie"].includes(params.get("guess")) && k===7 ? params.get("guess") : null;
    const show = params.has("relation") || location.hash==="#challenge";
    render(guessed);
    if (show) verdict();
    document.documentElement.classList.add("interactive");
    mirror.draw();
  }
  function fail() {
    document.documentElement.classList.remove("interactive");
    $("#ec-error").hidden=false;
    put("#ec-error",t("The calculation stopped. You can still read the table and proof.","计算中断，仍可查看计数表与证明。"));
  }
  window.addEventListener("error",fail);
  try { init(); } catch (err) {fail();throw err;}
})();
