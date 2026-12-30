// No autoplay or media requests. Seek by rendering the same pure scene at t.
(() => {
  "use strict";
  const {$,all,t,params,update}=UI;
  const duration=96,play=$("#play"),audio=$("#audio"),screen=$("#screen"),seek=$("#seek");
  const chapters=all("#script li").map(row=>({
    row,sec:Number(row.dataset.start),title:row.querySelector("h3").textContent,
    url:row.querySelector("a").getAttribute("href")
  }));
  const time=x=>Math.min(duration,Math.max(0,x));
  const stamp=s=>Math.floor(s/60)+":"+String(Math.floor(s%60)).padStart(2,"0");
  const given=params.get("s");
  let pos=/^\d{1,2}(\.\d{1,3})?$/.test(given)?time(+given):0;
  let sound=true,playing=false,pending=0,ctx=null,sources=[],next=0,start=0,offset=0;
  let lastChapter,frameId=0,lastDraw=-1,usingClock=false;
  const now=()=>usingClock?ctx.currentTime:performance.now()/1000;
  const current=()=>playing?time(offset+now()-start):pos;

  function draw(s,poster=s===0&&!playing) {
    drawClocks(poster?4.5:s);
    seek.value=s;
    seek.setAttribute("aria-valuetext",stamp(s)+" / 1:36");
    $("#elapsed").textContent=stamp(s)+" / 1:36";
    const scene=chapters.findLast(x=>x.sec<=s);
    if(scene!==lastChapter) {
      lastChapter=scene;
      $("#open-example").setAttribute("href",scene.url);
      for(const q of chapters) q.tab.setAttribute("aria-pressed",String(scene===q));
    }
    const line=globalThis.clockCaption||scene.title;
    if($("#caption").textContent!==line)$("#caption").textContent=line;
  }
  function sync() {
    for(const k of [...params.keys()]) if(k!=="s")params.delete(k);
    update({s:Math.round(pos*1000)/1000});
  }
  function stopAudio() {
    for(const node of sources){node.stop();node.disconnect();}
    sources=[];
    usingClock=false;
  }
  function stop() {
    pos=current();
    playing=false;
    pending++;
    cancelAnimationFrame(frameId);
    stopAudio();
    draw(pos);
    sync();
    play.textContent=pos>=duration?t("Replay","重播"):t("Play","播放");
    play.setAttribute("aria-pressed","false");
  }
  function schedule() {
    if(!usingClock)return;
    while(next<duration&&next<current()+1.25) {
      const end=Math.min(next+4,duration);
      if(end-next<1/22050)break;
      const node=ctx.createBufferSource();
      node.buffer=ClockSound.segment(ctx,next,end);
      node.connect(ctx.destination);
      const when=start+next-offset;
      const late=Math.max(0,ctx.currentTime-when);
      if(late<node.buffer.duration) {
        node.start(Math.max(when,ctx.currentTime),late);
        node.onended=()=>{node.disconnect();sources=sources.filter(n=>n!==node);};
        sources.push(node);
      }else node.disconnect();
      next=end;
    }
  }
  function tick() {
    if(!playing)return;
    const s=current();
    if(s>=duration){stop();return;}
    if(s-lastDraw>=1/40){draw(s);lastDraw=s;}
    schedule();
    frameId=requestAnimationFrame(tick);
  }
  function soundLabel() {
    audio.textContent=sound?t("Sound on","声音开"):t("Sound off","声音关");
    audio.setAttribute("aria-pressed",String(sound));
  }
  async function startPlaying() {
    const token=++pending;
    if(pos>=duration)pos=0;
    $("#fm-warning").textContent="";
    if(sound) {
      try {
        const Context=window.AudioContext||window.webkitAudioContext;
        if(!Context) throw Error("No Web Audio");
        ctx??=new Context();
        await ctx.resume();
        if(token!==pending)return;
        usingClock=true;
      } catch {
        if(token!==pending)return;
        sound=false;usingClock=false;
        soundLabel();
        $("#fm-warning").textContent=t("Sound unavailable. All results are visible.","无法播放声音。所有结果都有画面提示。");
      }
    }
    offset=next=pos;
    start=now();
    playing=true;
    $("#copied").textContent="";
    lastDraw=-1;
    play.textContent=t("Pause","暂停");
    play.setAttribute("aria-pressed","true");
    tick();
  }
  function go(s) {
    stop();pos=time(s);
    $("#copied").textContent="";
    draw(pos);sync();
    play.textContent=pos>=duration?t("Replay","重播"):t("Play","播放");
  }
  for(const chapter of chapters) {
    const b=document.createElement("button");
    b.textContent=chapter.title;
    b.addEventListener("click",()=>go(chapter.sec));
    chapter.tab=b;
    $(".fm-strip").append(b);
    chapter.row.querySelector(".jump").addEventListener("click",()=>{
      go(chapter.sec);play.focus({preventScroll:true});screen.scrollIntoView({block:"center"});
    });
  }
  play.addEventListener("click",()=>playing?stop():startPlaying());
  seek.addEventListener("input",()=>go(+seek.value));
  audio.addEventListener("click",()=>{
    const resume=playing;
    if(playing)stop();
    else pending++;
    sound=!sound;
    soundLabel();
    if(resume)startPlaying();
  });
  $("#copy-frame").addEventListener("click",async()=>{
    stop();update({},"#screen");
    const url=UI.share();
    try {
      await navigator.clipboard.writeText(url);
      $("#copied").textContent=t("Frame link copied","已复制当前镜头链接");
    } catch {$("#copied").textContent=url;}
  });
  const expand=$("#expand");
  if(document.fullscreenEnabled&&screen.requestFullscreen) {
    expand.hidden=false;
    expand.addEventListener("click",async()=>{
      try {
        if(document.fullscreenElement)await document.exitFullscreen();
        else await screen.requestFullscreen();
      } catch {
        $("#fm-warning").textContent=t("Fullscreen unavailable.","暂时无法全屏。");
      }
    });
    document.addEventListener("fullscreenchange",()=>{
      expand.textContent=document.fullscreenElement?t("Exit full screen","退出全屏"):t("Full screen","全屏");
    });
  }
  document.addEventListener("visibilitychange",()=>{if(document.hidden&&playing)stop();});
  window.addEventListener("pagehide",()=>{if(playing)stop();});
  draw(pos);
  if(pos>=duration)play.textContent=t("Replay","重播");
  sync();
  document.documentElement.classList.add("interactive");
})();
