// Original score. A short stereo impulse at each data point, without external media.
(() => {
  "use strict";

  function compose(tone) {
    const chord=(t,ns,d=4.5,v=.124)=>{
      ns.forEach((n,i)=>tone(t+i*.083,n,d,v/(1+.25*i),-.22+i*.2,"pad"));
      tone(t,ns[0]/2,2.55,v*.75,-.06,"felt");
    };
    const tune=(t,ns,step=.4,d=1.15,v=.14)=>{
      ns.forEach((n,i)=>{if(n)tone(t+step*i,n,d,v*(i%2?.97:1),i%2?-.27:.27,"glass")});
    };
    const result=(t,k,long=false)=>{
      const notes={A:[330,495],B:[495,330],tie:[392,392]}[TwoClocks.counts[k].result];
      notes.forEach((n,j)=>tone(t+(long?.228:.15)*j,n,long?.56:.146,j?.198:.223,
        j?.21:-.21,long?"glass":"data"));
    };
    chord(.08,[146.83,220,293.66],7.5);
    tune(.37,[440,659.26,880,0,587.33,493.88,440],.36,2.2,.122);
    for(let i=0;i<3;i++) {
      const t=2+i/.65;
      tone(t,146.83,.86,.09,-.15,"felt");
      tone(t+.76,220,.86,.115,.15,"felt");
      tone(t+1.41,[880,739.99,659.26][i],.5,.087,.2);
    }
    chord(7.88,[130.81,196,329.63],6.5);
    for(let i=0;i<6;i++) {
      result(8+i*.92,i+1,true);
      tone(8+i*.92,[196,146.83,164.81,146.83,130.81,98][i],1.1,.103,0,"felt");
    }
    tone(14.2,196,1,.08,.15);
    tone(15.1,196,1,.08,-.15);
    result(16.02,7,true);
    chord(16.05,[110,164.81,246.94,329.63],5.7);
    tune(16.7,[659.26,987.77,0,739.99,659.26,493.88],.39,2.2,.103);
    chord(21.58,[146.83,220,329.63],6);
    [[1,1],[-1,-1],[1,-1],[-1,1]].forEach(([x,y],i)=>{
      const t=22.2+.9*i;
      tone(t,x>0?440:329.63,.68,.149,-.44);
      tone(t+.23,y>0?659.26:493.88,.8,.149,.44);
      tone(t+.47,[146.83,164.81,196,220][i],.61,.139,0,"felt");
    });
    chord(26.6,[98,146.83,246.94],4.9);
    tune(26.82,[587.33,440,0,369.99,293.66],.45,1.83,.11);
    chord(30.64,[130.81,196,246.94],6.1);
    tune(30.94,[329.63,392,440,493.88,587.33,659.26,783.99,880],.11,.78,.1);
    tone(32.11,329.63,2,.142,-.28,"felt");
    tone(32.64,392,1.87,.142,.28,"felt");
    tune(35.4,[783.99,659.26,587.33,493.88,440,392],.095,.35,.098);
    chord(36.22,[110,164.81,329.63],4.55);
    tune(36.44,[493.88,0,739.99,0,659.26],.51,1.98,.121);
    chord(40.61,[146.83,220,293.66],5.6);
    tune(41.29,[392,493.88,587.33],.41,1.52,.148);
    chord(44.62,[98,146.83,246.94],4.3);
    tune(44.7,[392,493.88,587.33],.089,1.99,.124);
    // During the fold the height of the second row selects a pitch.
    const pitch=h=>[220,246.94,293.66,329.63,392,440,493.88,587.33,659.26][h+3];
    TwoClocks.fold(7,1,22).heights.forEach((h,i)=>{
      const t=i<=3?49.1+.7*i:52.5+.55*(i-3);
      tone(t,pitch(h),1.4,.206,-.21,"glass");
      if(i===3)tone(t,196,3,.196,0,"felt");
    });
    chord(55.5,[110,164.81],4.55,.103);
    for(const [t,hs,dt] of [[55.5,[5,4,3,2,1,0,-1,-2,-3],.195],
      [58.45,[-3,-1,1,3,5],.134],[59.37,[5,3,1,-1,-3],.134]]) {
      hs.forEach((h,i)=>tone(t+dt*i,pitch(h),.61,dt>.15?.157:.103,.22,"glass"));
    }
    chord(60.72,[146.83,220],5.5,.093);
    TwoClocks.fold(7,1,43).heights.forEach((h,i)=>tone(61.12+4.78*i/7,pitch(h),.72,.2,-.21));
    chord(65.9,[146.83,220,329.63],3.2);
    tone(65.91,587.33,2.63,.169,-.1,"glass");
    chord(69.16,[130.81,196,246.94],4.7,.097);
    for(let j=0;j<2;j++) {
      [329.63,392,493.88,587.33,659.26,783.99].forEach((n,i)=>{
        tone(69.62+1.25*j+i*.182,n,.46,.096,-.32+.64*j);
        tone(69.69+1.25*j+i*.182,n,.42,.079,.32-.64*j);
      });
      tone(71.05+1.25*j,987.77,1.5,.159,-.3+.6*j,"glass");
    }
    chord(72.89,[110,164.81,246.94],3.97);
    result(73,7,true);
    result(74.06,7,true);
    for(let i=0;i<3;i++)result(76.92+i*.57,8+2*i,true);
    tone(78.67,246.94,.86,.123,0,"felt");
    chord(80.12,[110,164.81,220],4.6);
    TwoClocks.fold(14,1,5462).heights.forEach((h,i)=>tone(80.32+3.11*i/14,pitch(h),.39,.153,.19));
    chord(83.6,[98,146.83,246.94],3.98);
    result(83.85,14,true);
    result(84.97,14,true);
    // Nothing else plays over these 16 pairs.
    for(let k=1;k<=16;k++)result(88.25+(k-1)*.34,k);
    chord(94.04,[110,164.81,246.94,329.63],1.94,.123);
    tone(94.15,493.88,1.81,.125,.06,"glass");
  }

  const instruments={
    glass:[.003,[1,1,4.5],[2.002,.32,7],[3.025,.112,14],[5.033,.036,19]],
    felt:[.015,[1,.86,3.2],[2.001,.3,5],[3.01,.064,10]],
    pad:[.195,[.998,.65,2.1],[1.002,.65,2.1],[2.003,.12,3.8]],
    data:[.002,[1,1,3.6],[2,.13,8],[3,.03,9]],
    wood:[.002,[1,1,6.6],[2.76,.17,20],[5.32,.039,26]]
  };
  // Render on demand in short segments. Seeking has constant memory cost.
  const notes=[];
  compose((t,hz,d,v,p,voice="wood")=>notes.push({t,hz,d,v,p,voice}));
  function segment(ctx,start,end) {
    const sr=22050,length=Math.round(sr*(end-start));
    const buf=ctx.createBuffer(2,length,sr);
    const left=buf.getChannelData(0),right=buf.getChannelData(1);
    for(const {t,hz,d,v,p,voice} of notes) {
      if(t>=end||t+d<=start)continue;
      const [attack,...partials]=instruments[voice],pan=(1+p)*Math.PI/4;
      const offset=Math.round((t-start)*sr),samples=Math.round(d*sr);
      const a=v*Math.cos(pan)*1.65,b=v*Math.sin(pan)*1.65;
      const l=Math.max(0,-offset),u=Math.min(samples,length-offset);
      for(const [harmonic,amp,decay] of partials) {
        const omega=2*Math.PI*hz*harmonic/sr,fall=Math.exp(-decay/samples);
        let env=amp*Math.exp(-l*decay/samples);
        for(let i=l;i<u;i++) {
          const r=1-i/samples;
          const s=env*Math.min(1,i/(sr*attack))*Math.min(1,11*r)*
            (voice==="pad"?r**1.4:1)*Math.sin(omega*i);
          left[i+offset]+=a*s;
          right[i+offset]+=b*s;
          env*=fall;
        }
      }
    }
    return buf;
  }
  globalThis.ClockSound={segment,notes};
})();
