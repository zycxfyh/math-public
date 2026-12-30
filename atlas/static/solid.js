// Assemble a Schlegel diagram of the four-cube. A binary STL has no colors or
// physical units. Use millimetres, with a larger bead for a selected vertex
// and a box when the two traces overlap there.
(() => {
  'use strict';
  function assemble(model, mask, overlap) {
    if (![mask,overlap].every(x=>Number.isInteger(x) && x>=0 && x<=65535) || (overlap & ~mask))
      throw new RangeError('Invalid vertex set');
    return Array.from({length:16},(_,v)=>{
      const kind = overlap & (1<<v) ? 2 : mask & (1<<v) ? 1 : 0;
      const part = model.parts[v>>3][kind];
      const signs = [1,2,4].map(bit=>v & bit ? -1 : 1);
      const reverse = signs[0]*signs[1]*signs[2] < 0;
      const points = part.points.map(([x,y,z])=>[x*signs[0]||0,y*signs[1]||0,z*signs[2]||0]);
      const triangles = part.triangles;
      return {v,kind,points,triangles,reverse};
    });
  }
  function faces(pieces, emit) {
    for (const piece of pieces) {
      const {points,triangles:t,reverse} = piece;
      for (let i=0; i<t.length; i+=3) {
        const a=points[t[i]], b=points[t[i+(reverse?2:1)]], c=points[t[i+(reverse?1:2)]];
        const u=b[0]-a[0], v=b[1]-a[1], w=b[2]-a[2];
        const r=c[0]-a[0], s=c[1]-a[1], q=c[2]-a[2];
        const x=v*q-w*s, y=w*r-u*q, z=u*s-v*r, size=Math.hypot(x,y,z);
        if (!(size>0)) throw new RangeError('Degenerate triangle');
        emit(a,b,c,[x/size,y/size,z/size],piece);
      }
    }
  }
  function stl(model,mask,overlap) {
    const pieces = assemble(model,mask,overlap);
    const count = pieces.reduce((n,p)=>n+p.triangles.length/3,0);
    const data=new ArrayBuffer(84+50*count);
    const view=new DataView(data);
    const hex=x=>x.toString(16).padStart(4,'0').toUpperCase();
    const header='Proof Atlas / four-cube / mm / mask '+hex(mask)+' / overlap '+hex(overlap);
    new Uint8Array(data).set(new TextEncoder().encode(header));
    view.setUint32(80,count,true);
    let pos=84;
    faces(pieces,(a,b,c,normal)=>{
      for (const point of [normal,a,b,c]) for (const x of point) {
        view.setFloat32(pos,x,true);
        pos+=4;
      }
      pos+=2;
    });
    return data;
  }
  globalThis.CubeSolid={assemble,faces,stl};
})();
