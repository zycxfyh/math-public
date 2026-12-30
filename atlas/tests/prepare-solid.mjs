// Six reusable mesh parts. A vertex owns a marker and the first half of each
// incident rod. Reflections place them at any of the sixteen signed corners.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import Module from 'manifold-3d';
import '../static/solid.js';

const segments = 12;
const sides = [48,21];
const delta = (sides[0] - sides[1])/2;
const cross = ([a,b,c],[u,v,w]) => [b*w-c*v,c*u-a*w,a*v-b*u];
const dot = (a,b) => a.reduce((s,x,i)=>s+x*b[i],0);
const unit = a => a.map(x=>x/Math.hypot(...a));
const add = (a,b) => a.map((x,i)=>x+b[i]);
const scale = (a,s) => a.map(x=>x*s);

export async function createParts() {
  const runtime = await Module();
  runtime.setup();
  const { Manifold } = runtime;
  function halfRod(start, direction, length) {
    const d = unit(direction);
    const end = add(start,scale(direction,length));
    const u = unit(cross(d,d[2] ? [0,1,0] : [0,0,1]));
    const v = cross(d,u);
    const points = [];
    for (let i=0; i<segments; i++) {
      const a = i*2*Math.PI/segments;
      const offset = add(scale(u,1.65*Math.cos(a)),scale(v,1.65*Math.sin(a)));
      points.push(add(start,offset),add(end,offset));
    }
    return {d,end,solid:Manifold.hull(points)};
  }
  function part(layer, kind) {
    const s = sides[layer], origin = [-s,-s,-s];
    const rods = [[1,0,0],[0,1,0],[0,0,1]].map(d=>halfRod(origin,d,s));
    rods.push(halfRod(origin,[1,1,1],layer ? -delta : delta));
    const marker = kind === 2 ? Manifold.cube(15,true) : Manifold.sphere(kind === 1 ? 7.4 : 4.25,20);
    const center = marker.translate(origin);
    const solid = Manifold.union([center,...rods.map(r=>r.solid)]);
    assert.equal(solid.status(),'NoError');
    assert.equal(solid.genus(),0);
    const mesh = solid.getMesh64();
    const points = Array.from({length:mesh.numVert},(_,i) =>
      Array.from(mesh.vertProperties.slice(3*i,3*i+3),v=>Math.round(v*1e5)/1e5));
    const triangles = [];
    const ends = rods.map(({d,end}) =>
      points.map(p=>Math.abs(dot(d,p)-dot(d,end))<0.00002));
    for (const plane of ends) assert.equal(plane.filter(Boolean).length,segments);
    for (let i=0; i<mesh.triVerts.length;i+=3) {
      const tri = Array.from(mesh.triVerts.slice(i,i+3));
      if (!ends.some(plane=>tri.every(i=>plane[i]))) triangles.push(...tri);
    }
    assert.equal(mesh.numTri - triangles.length/3,4*(segments-2));
    for (const m of [marker,center,solid,...rods.map(r=>r.solid)]) m.delete();
    return {points, triangles};
  }
  return {sides, segments, parts:sides.map((s,i)=>[0,1,2].map(kind=>part(i,kind)))};
}

if (process.argv.includes('--write')) {
  const parts = await createParts();
  const path = new URL('../figures/', import.meta.url);
  const mesh = globalThis.CubeSolid.stl(parts,0x0357,1);
  fs.writeFileSync(new URL('cube-parts.json',path),JSON.stringify(parts)+'\n');
  fs.writeFileSync(new URL('cube-0357.stl',path),new Uint8Array(mesh));
  console.log('Wrote the six marker shapes and the overlapping 0357 example.');
}
