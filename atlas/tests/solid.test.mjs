import assert from 'node:assert/strict';
import fs from 'node:fs';
import test from 'node:test';
import Module from 'manifold-3d';
import {createParts} from './prepare-solid.mjs';
import '../static/solid.js';

const {assemble,faces,stl} = globalThis.CubeSolid;
const figures = new URL('../figures/',import.meta.url);
const model = JSON.parse(fs.readFileSync(new URL('cube-parts.json',figures),'utf8'));
const key = p => p.map(Math.fround).join(',');
const edge = (a,b) => key(a)+'/'+key(b);

test('six marker shapes regenerate from the construction and match the GitHub STL', async () => {
  assert.deepEqual(await createParts(),model);
  const bytes = fs.readFileSync(new URL('cube-0357.stl',figures));
  assert.ok(bytes.equals(Buffer.from(stl(model,0x0357,1))));
  for (const wrong of [[-1,0],[65536,0],[1,2],[3,.5],[NaN,0],[3,-1]]) {
    assert.throws(()=>stl(model,...wrong),RangeError);
  }
});

test('all marker choices have exactly the same oriented seams at each corner', () => {
  const seams = new Map();
  for (const [selected,overlap] of [[0,0],[65535,0],[65535,65535]]) {
    for (const part of assemble(model,selected,overlap)) {
      const unmatched = new Set(), edges = new Set();
      faces([part],(a,b,c)=>{
        for (const [u,v] of [[a,b],[b,c],[c,a]]) {
          const link=edge(u,v);
          assert.ok(!edges.has(link),'double directed edge');
          edges.add(link);
          if (!unmatched.delete(edge(v,u))) unmatched.add(link);
        }
      });
      assert.equal(unmatched.size,4*model.segments);
      if (!selected) seams.set(part.v,unmatched);
      else assert.deepEqual(unmatched,seams.get(part.v));
    }
  }
  // For every seam segment, the opposite comes from exactly the corner
  // obtained by toggling one bit. This covers all assignments of marker types.
  for (const [i,links] of seams) {
    const counts = new Map();
    for (const link of links) {
      const reverse=link.split('/').reverse().join('/');
      const neighbors=[...seams].filter(([,edges])=>edges.has(reverse));
      assert.equal(neighbors.length,1);
      const bit = neighbors[0][0]^i;
      counts.set(bit,(counts.get(bit)||0)+1);
    }
    assert.deepEqual(counts,new Map([1,2,4,8].map(k=>[k,model.segments])));
  }
});

test('binary STL files round-trip as a single oriented solid with the 17 handles of the cube graph', async () => {
  const md=await Module();
  md.setup();
  for (const [mask,overlap] of [[0,0],[1,0],[0xffff,0],[0x0357,0],[0x0357,1],[0xaaaa,0],[0xfffe,0],[0xffff,0xffff]]) {
    const bytes=stl(model,mask,overlap),view=new DataView(bytes);
    const triangles=view.getUint32(80,true);
    assert.equal(bytes.byteLength,84+triangles*50);
    const index=new Map(),vertices=[],indices=[],edges=new Set();
    function read(offset) { return [0,4,8].map(i=>view.getFloat32(offset+i,true)); }
    for (let pos=84;pos<bytes.byteLength;pos+=50) {
      const normal=read(pos);
      const points=[12,24,36].map(i=>read(pos+i));
      assert.equal(view.getUint16(pos+48,true),0);
      assert.ok(Math.abs(Math.hypot(...normal)-1)<1e-5);
      const [i,j,k]=points.map(p=>{
        if (!index.has(key(p))) {
          index.set(key(p),index.size);
          vertices.push(...p);
        }
        return index.get(key(p));
      });
      indices.push(i,j,k);
      const u=points[1].map((x,i)=>x-points[0][i]),v=points[2].map((x,i)=>x-points[0][i]);
      const area=normal.reduce((s,n,d)=>s+n*(u[(d+1)%3]*v[(d+2)%3]-u[(d+2)%3]*v[(d+1)%3]),0);
      assert.ok(area>0,'normal must be consistent with orientation after binary32 rounding');
      for(const [a,b] of [[i,j],[j,k],[k,i]]) {
        assert.ok(!edges.has(a+','+b));
        edges.add(a+','+b);
      }
    }
    for(const link of edges) assert.ok(edges.has(link.split(',').reverse().join(',')));
    assert.equal(index.size-edges.size/2+triangles,-32);
    const mesh=new md.Mesh({numProp:3,vertProperties:new Float32Array(vertices),triVerts:new Uint32Array(indices)});
    const solid=new md.Manifold(mesh);
    assert.equal(solid.status(),'NoError');
    assert.equal(solid.genus(),17);
    const pieces=solid.decompose();
    assert.equal(pieces.length,1);
    assert.ok(solid.volume()>0);
    for (const p of [...pieces,solid]) p.delete();
  }
});
