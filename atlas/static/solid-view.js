// Render the triangles used for STL export with an orthographic camera.
// A depth and vertex buffer let a click select only the frontmost bead.
(() => {
  'use strict';
  const { $, all, t, int, update, params } = UI;
  const colors = [[13,117,100],[184,72,39],[73,88,165],[143,85,20]];
  const rod = [139,165,156], small = [78,105,100], box = [201,90,25];
  const home = [147,23];

  function prepare(mask,planes) {
    const overlap = planes.length === 2 ? planes[0].mask & planes[1].mask : 0;
    const parts = CubeSolid.assemble(CubeParts,mask,overlap);
    const faces = [];
    for (const part of parts) {
      const v = part.v, radius = CubeParts.sides[v>>3];
      const paint = part.kind === 2 ? box : colors[planes.findIndex(p=>p.mask & (1<<v))] || small;
      const hub = new Set(part.points.filter(p=>p.every(x=>Math.abs(Math.abs(x)-radius)<=7.501)));
      const index = new Map(part.points.map((p,i)=>[p,i]));
      part.screen = part.points.map(()=>[0,0,0]);
      CubeSolid.faces([part],(a,b,c,normal)=>{
        const bead = hub.has(a) && hub.has(b) && hub.has(c);
        const [u,w,r] = [a,b,c].map(p=>part.screen[index.get(p)]);
        faces.push({u,w,r,normal,color:bead ? paint : rod,pick:bead ? v+1 : 0});
      });
    }
    return {mask,overlap,parts,faces};
  }

  function renderer(canvas) {
    const ctx=canvas.getContext('2d');
    const width=canvas.width, height=canvas.height;
    const image=ctx.createImageData(width,height), rgba=image.data;
    const depth=new Float32Array(width*height), hits=new Uint8Array(width*height);
    function paint(scene,yaw,pitch) {
      const radians=Math.PI/180;
      const cx=Math.cos(pitch*radians), sx=Math.sin(pitch*radians);
      const cy=Math.cos(yaw*radians), sy=Math.sin(yaw*radians);
      const scale=height/196;
      depth.fill(-Infinity);
      hits.fill(0);
      rgba.fill(0);
      for (const {points,screen} of scene.parts) {
        for (let i=0;i<points.length;i++) {
          const [x,y,z]=points[i], back=cy*z-sy*x;
          screen[i][0]=width/2+scale*(cy*x+sy*z);
          screen[i][1]=height/2-scale*(cx*y-sx*back);
          screen[i][2]=sx*y+cx*back;
        }
      }
      for (const {u,w,r,normal,color,pick} of scene.faces) {
        const [x,y,z]=normal, back=cy*z-sy*x;
        const nx=cy*x+sy*z, ny=cx*y-sx*back, nz=sx*y+cx*back;
        if (nz<=0) continue;
        const light=0.62+0.5*Math.max(0, -.43*nx+.69*ny+.58*nz);
        const glint=38*Math.max(0,-.22*nx+.36*ny+.90*nz)**18;
        const red=light*color[0]+glint,green=light*color[1]+glint,blue=light*color[2]+glint;
        const ax=w[0]-u[0],ay=w[1]-u[1],bx=r[0]-u[0],by=r[1]-u[1];
        const det=ax*by-ay*bx;
        if (Math.abs(det)<1e-9) continue;
        const minX=Math.max(0,Math.ceil(Math.min(u[0],w[0],r[0])));
        const maxX=Math.min(width-1,Math.floor(Math.max(u[0],w[0],r[0])));
        const minY=Math.max(0,Math.ceil(Math.min(u[1],w[1],r[1])));
        const maxY=Math.min(height-1,Math.floor(Math.max(u[1],w[1],r[1])));
        for (let j=minY;j<=maxY;j++) for (let i=minX;i<=maxX;i++) {
          const s=((i-u[0])*by-(j-u[1])*bx)/det;
          const v=(ax*(j-u[1])-ay*(i-u[0]))/det;
          if (s < -1e-7 || v < -1e-7 || s+v>1.0000001) continue;
          const h=u[2]+s*(w[2]-u[2])+v*(r[2]-u[2]);
          const p=j*width+i;
          if (h<=depth[p]) continue;
          depth[p]=h;
          hits[p]=pick;
          const k=4*p;
          rgba[k]=red;
          rgba[k+1]=green;
          rgba[k+2]=blue;
          rgba[k+3]=255;
        }
      }
      ctx.putImageData(image,0,0);
    }
    function pick(e) {
      const bounds=canvas.getBoundingClientRect();
      const i=Math.floor((e.clientX-bounds.left)*width/bounds.width);
      const j=Math.floor((e.clientY-bounds.top)*height/bounds.height);
      return i>=0 && i<width && j>=0 && j<height ? hits[j*width+i]-1 : -1;
    }
    return {paint,pick};
  }

  globalThis.CubeView = toggle => {
    let active=params.get('view')==='3d';
    let yaw=int('yaw',home[0],0,359), pitch=int('pitch',home[1],0,359);
    const canvas=$('#solid'), info=$('#solid-info'), controls=$('#vertex-tools');
    const displayPane=$('.cube-display'), results=$('.lab-panel .results');
    let view,scene,mask,planes,drag,frame=0;
    const label=x=>x.toString(16).padStart(4,'0').toUpperCase();
    function draw() {
      frame=0;
      if (!active) return;
      scene ||= prepare(mask,planes);
      view ||= renderer(canvas);
      view.paint(scene,yaw,pitch);
      const selected=scene.parts.filter(p=>p.kind>0).length;
      const overlap=scene.parts.filter(p=>p.kind===2).map(p=>p.v);
      const text=t('Mask '+label(mask)+' · '+selected+' selected', '掩码 '+label(mask)+' · 已选 '+selected+' 点')+
        (overlap.length ? t(' · shared vertex ',' · 重叠点 ')+overlap.join(', ') : t(' · no overlap',' · 无重叠'));
      info.textContent=text;
      canvas.setAttribute('aria-label',t('Four-cube model. ','四维立方体模型。')+text);
    }
    function sync() {
      $('#poster-status').textContent='';
      update({view:active?'3d':'',yaw:active && yaw!==home[0]?yaw:'',pitch:active && pitch!==home[1]?pitch:''});
    }
    function display(show) {
      active=show;
      $('#model-panel').hidden=!active;
      controls.classList.toggle('rotating',active);
      if (active && controls.parentNode !== results) results.prepend(controls);
      if (!active && controls.parentNode !== displayPane) displayPane.append(controls);
      $('#slices-view').setAttribute('aria-pressed',String(!active));
      $('#model-view').setAttribute('aria-pressed',String(active));
      sync();
      if (active) draw();
    }
    function turn(y,p) {
      const angle=a=>((Math.round(a)%360)+360)%360;
      yaw=angle(y);
      pitch=angle(p);
      if (!frame) frame=requestAnimationFrame(draw);
    }
    $('#model-view').onclick=()=>display(true);
    $('#slices-view').onclick=()=>display(false);
    for (const button of all('[data-turn]')) button.onclick=()=>{
      const [y,p]=button.dataset.turn.split(' ').map(Number);
      turn(yaw+y,pitch+p);
      sync();
    };
    $('#home-view').onclick=()=>{turn(...home); sync();};
    canvas.onpointerdown=e=>{
      if (!e.isPrimary || e.button!==0) return;
      canvas.setPointerCapture(e.pointerId);
      drag={id:e.pointerId,x:e.clientX,y:e.clientY,yaw,pitch,moved:false};
    };
    canvas.onpointermove=e=>{
      if (!drag) {
        const v=view.pick(e);
        canvas.title=v<0 ? '' : t('Toggle vertex ','切换顶点 ')+v;
        canvas.style.cursor=v<0?'grab':'pointer';
        return;
      }
      if (drag.id!==e.pointerId) return;
      const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
      if (Math.hypot(dx,dy)>4) drag.moved=true;
      if (!drag.moved) return;
      canvas.style.cursor='grabbing';
      turn(drag.yaw+dx*.5,drag.pitch+dy*.5);
    };
    function release(e) {
      if (!drag || drag.id!==e.pointerId) return;
      const v=e.type==='pointerup' && !drag.moved ? view.pick(e) : -1;
      drag=null;
      canvas.style.cursor='grab';
      sync();
      if (v>=0) toggle(v);
    }
    canvas.onpointerup=canvas.onpointercancel=canvas.onlostpointercapture=release;
    $('#save-solid').onclick=()=>{
      const bytes=CubeSolid.stl(CubeParts,mask,scene.overlap);
      const link=document.createElement('a');
      link.href=URL.createObjectURL(new Blob([bytes],{type:'model/stl'}));
      link.download='cube-'+label(mask)+'-'+(scene.overlap?'overlap':'disjoint')+'.stl';
      link.click();
      setTimeout(()=>URL.revokeObjectURL(link.href),2000);
    };
    return (target,shown)=>{
      mask=target;
      planes=shown;
      scene=null;
      display(active);
    };
  };
})();
