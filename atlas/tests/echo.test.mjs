import { test } from 'node:test';
import assert from 'node:assert/strict';
import '../echo/engine.js';
const { MAX, counts, route, tapes, fold, kinds, relations, challenge, receipt } = TwoClocks;

test('Enumerate all four-letter words to length 8 and compare each clock', () => {
  for(let k=0;k<=8;k++) {
    const total=[0n,0n];
    for(let bits=0;bits<4**k;bits++) {
      let a=0,b=0;
      for(let j=0;j<k;j++) {
        const i=(bits>>(j*2)) & 3;
        a+=[1,-1,6,-6][i];
        b+=[1,-1,8,-8][i];
      }
      if(a%21===0)total[0]++;
      if(b%21===0)total[1]++;
    }
    assert.deepEqual(total,[counts[k].a,counts[k].b]);
  }
  assert.deepEqual(counts.slice(0,15).map(d=>d.gap),[0n,0n,0n,0n,0n,0n,0n,2n,0n,18n,0n,110n,0n,572n,-2n]);
  assert.deepEqual([counts[28].a,counts[28].b],[3801465021183370n,3801465023551452n]);
});

test('Every one of 420 claims returns the earliest allowed exception',()=>{
  for(let start=0;start<MAX;start++) for(const kind of kinds) for(const relation of relations) {
    const claim=challenge(start,kind,relation);
    const violates=({a,b})=>({A:a<=b,B:a>=b,tie:a!==b,notA:a>b,notB:b>a})[relation];
    const eligible=counts.filter(d=>d.steps>=start&&(kind==='all'||(d.steps%2?'odd':'even')===kind));
    assert.equal(claim.firstFailure,eligible.find(violates)?.steps??null);
    assert.ok(claim.checkpoints.every(x=>eligible.some(d=>d.steps===x)));
  }
  assert.throws(()=>challenge(28,'even','tie'));
  assert.throws(()=>challenge(-1,'odd','B'));
  assert.throws(()=>challenge(0,'positive','tie'));
  for (let k=0;k<=MAX;k++) {
    const {p,q}=tapes(k);
    const r=receipt(k,p,q,challenge(0,'even','tie'),{first:7,pair:22});
    assert.equal(r.path.p.length,k);
    assert.equal(r.counterexample.steps,14);
    assert.equal(r.observation.words,4n**BigInt(k));
  }
  assert.throws(()=>route('+-','+'));
  assert.throws(()=>route('++','ab'));
});

test('All 11010 rows pair by the first hit, with one survivor per fixed sum',()=>{
  for(const [k,n] of [[7,43],[14,5462]]) for(const dir of [-1,1]) {
    const originals=new Set(), mates=new Set();
    const p=(dir===1?'+':'-').repeat(k);
    for(let index=1;index<=n;index++) {
      const d=fold(k,dir,index);
      const start=route(p,d.q);
      const [w,l]=k===7?['a','b']:['b','a'];
      assert.equal(start[w].at(-1),0);
      assert.notEqual(start[l].at(-1),0);
      originals.add(d.q);
      if(index===n) {
        assert.equal(d.hit,-1);
        assert.equal(d.other,null);
        assert.ok(d.heights.every(y=>(y-dir*k)%3!==0));
        continue;
      }
      const finish=route(p,d.other);
      assert.equal(finish[l].at(-1),0);
      assert.notEqual(finish[w].at(-1),0);
      const y=[0];
      for(const sign of d.other)y.push(y.at(-1)+(sign==='+'?1:-1));
      const hit=y.findIndex(v=>(v-dir*k)%3===0);
      assert.equal(hit,d.hit);
      assert.ok(hit>0 && hit<k);
      assert.deepEqual(y.map((v,i)=>i<=hit?v:2*y[hit]-v),d.heights);
      mates.add(d.other);
    }
    assert.equal(originals.size,n);
    assert.equal(mates.size,n-1);
  }
  for(const args of [[7,1,44],[14,1,0],[7,0,7],[6,1,1]])assert.throws(()=>fold(...args));
});
