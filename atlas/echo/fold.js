// An explicit involution, separate from the counting recurrence.
(() => {
  "use strict";
  const { $, t, params, int } = UI;
  const { fold, mod } = TwoClocks;
  const signed = x => String(x).replace("-","−");
  const word = q => q.replaceAll("-","−");
  const put = (id, value) => { $("#"+id).textContent=value; };
  function makeMirror(sync, play) {
    const select=$("#choose-p"), row=$("#pair-number"), hinge=$("#angle");
    if (["7","-7","14","-14"].includes(params.get("first"))) select.value=params.get("first");
    let d, anim=0, scale, top, chartWidth;
    const coord = (i,y) => [36+(chartWidth-58)*i/d.k, 19+(top-y)*scale];
    const points = (a,start=0)=>a.map((v,i)=>coord(i+start,v).join(",")).join(" ");
    function frame(deg) {
      hinge.value=String(deg);
      put("angle-label",deg+"°");
      put("bend",deg===180?t("Unfold","还原"):t("Reflect tail","翻过去"));
      const ctx=$("#swing");
      if (!ctx) return;
      // Orthographic projection of a rotation around the first hit.
      const h=d.heights[d.hit], c=Math.cos(deg*Math.PI/180);
      const y=d.heights.slice(d.hit).map(v=>h+(v-h)*c);
      ctx.setAttribute("points",points(y,d.hit));
      const [cx,cy]=coord(d.k,y.at(-1));
      $("#tip").setAttribute("cx",cx);
      $("#tip").setAttribute("cy",cy);
      $("#fold-second").classList.toggle("ec-picked",deg===180);
      $("#fold-first").classList.toggle("ec-picked",deg===0);
    }
    function draw() {
      const {k,p,heights:a,wall,hit,other}=d;
      chartWidth=$("#mirror").getBoundingClientRect().width < 485 ? 410 : 680;
      const h=a[hit];
      const b=other ? a.map((x,i)=>i<hit ? x:2*h-x) : [];
      const low=Math.min(wall-3,...a,...b), high=Math.max(wall,...a,...b);
      top=high;
      scale=248/(high-low);
      let svg="";
      for (let y=low;y<=high;y++) {
        const cy=coord(0,y)[1], isWall=mod(y,3)===wall;
        const show=isWall || y===0 || scale>=22;
        if (show) {
          svg+=`<path d="M30 ${cy} H${chartWidth-18}" class="${isWall?'ec-wall':'ec-grid'}"/>
            <text x="25" y="${cy}" text-anchor="end" dy=".33em">${signed(y)}</text>`;
        }
      }
      for (let i=0;i<=k;++i) {
        const cx=coord(i,0)[0];
        svg+=`<path d="M${cx} 14V274" class="ec-grid"/>
          <text x="${cx}" y="300" text-anchor="middle">${i}</text>`;
      }
      const who=k===7?"A":"B", mate=k===7?"B":"A";
      if (other) svg+=`<polyline class="ec-ghost ec-${mate}" points="${points(b)}"/>`;
      svg+=`<polyline class="ec-qpath ec-${who}" points="${points(a)}"/>`;
      a.forEach((v,i)=>{
        const [x,y]=coord(i,v);
        svg+=`<circle class="ec-bead ec-${who}" cx="${x}" cy="${y}" r="4"/>`;
      });
      if (other) {
        const [x,y]=coord(hit,h);
        svg+=`<polyline class="ec-swing ec-${mate}" id="swing"/>
          <circle class="ec-bead ec-${mate}" id="tip" r="6"/>
          <circle class="ec-pivot" cx="${x}" cy="${y}" r="8"/>`;
      }
      $("#mirror").setAttribute("viewBox",`0 0 ${chartWidth} 316`);
      $("#mirror").innerHTML=svg;
      const summary=t("Heights by step ","各步高度为 ")+a.join(", ")+
        (other?t(". First hit at step "+hit+". Paired heights ","。第 "+hit+" 步首次触线。配对路线为 ")+b.join(", "):t(". No hit.","。始终未触线。"));
      $("#mirror").setAttribute("aria-label",summary);
      $("#hinge").hidden=!other;
      $("#fold-second").hidden=!other;
      $("#fold-first").className="ec-"+who;
      $("#fold-second").className="ec-"+mate;
      put("fold-first",who+"  "+word(d.q)+" ↗");
      if (other) put("fold-second",mate+"  "+word(other)+" ↗");
      put("fold-rule",t("Length "+k+". A wants remainder "+mod(-p,3)+", B wants 0. Dashed lines mark remainder "+wall+".",
        "走 "+k+" 步。A 要余 "+mod(-p,3)+"，B 要余 0。虚线标出除以 3 余 "+wall+" 的高度。"));
      const detail=other ?
        t("The first hit is at step "+hit+", height "+h+". Flip all signs after it to exchange "+who+" and "+mate+".",
          "第 "+hit+" 步首次触线，高度为 "+signed(h)+"。把后面的符号全翻转，"+who+" 的回返就配给了 "+mate+"。")
        : t("No hit. Each sign was forced. One return on "+who+" has no partner here. Reverse P to find the other one.",
          "没有碰到虚线。每一步都别无选择，"+who+" 多出一条。换成相反的 P 再看另一条。");
      put("paired",detail);
      frame(other?Number(hinge.value):0);
    }
    function selectRow(n) {
      cancelAnimationFrame(anim);
      const p=Number(select.value);
      d=fold(Math.abs(p),Math.sign(p),n);
      row.max=String(d.size);
      row.value=String(d.index);
      put("pair-label",t("Row ","第 ")+d.index+" / "+d.size+t(""," 行"));
      $("#pair-prev").disabled=n===1;
      $("#pair-next").disabled=n===d.size;
      put("last-pair", d.other ? t("Find the leftover","找落单的那条") : t("Back to a pair","回到成对的路线"));
      hinge.value="0";
      draw();
    }
    function choose(n){selectRow(n);sync();}
    function openWalk(q) {play((d.dir===1?"+":"-").repeat(d.k),q);}
    $("#pair-prev").onclick=()=>choose(d.index-1);
    $("#pair-next").onclick=()=>choose(d.index+1);
    $("#last-pair").onclick=()=>choose(d.other ? d.size : d.k===7?22:1);
    $("#fold-first").onclick=()=>openWalk(d.q);
    $("#fold-second").onclick=()=>openWalk(d.other);
    row.oninput=()=>choose(Number(row.value));
    select.onchange=()=>{
      const k=Math.abs(Number(select.value));
      choose(!d.other ? (k===7?43:5462) : k===d.k?d.index:k===7?22:1);
    };
    hinge.oninput=()=>{cancelAnimationFrame(anim);frame(Number(hinge.value));};
    $("#bend").onclick=()=>{
      cancelAnimationFrame(anim);
      const from=Number(hinge.value), to=from===180?0:180, start=performance.now();
      if (matchMedia("(prefers-reduced-motion: reduce)").matches) {frame(to);return;}
      const step=now=>{
        const r=Math.max(0,Math.min(1,(now-start)/730));
        frame(Math.round(from+(to-from)*r));
        if (r<1) anim=requestAnimationFrame(step);
      };
      anim=requestAnimationFrame(step);
    };
    selectRow(int("pair",Math.abs(+select.value)===7?22:1,1,Math.abs(+select.value)===7?43:5462));
    const media=matchMedia("(max-width: 590px)");
    media.addEventListener?.("change",draw);
    return {
      params:()=>({first:d.p,pair:d.index}), draw,
      set(p,n) {select.value=String(p);selectRow(n);}
    };
  }
  globalThis.createClockMirror=makeMirror;
})();
