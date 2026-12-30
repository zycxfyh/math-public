import {test} from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import '../echo/dials.js';

const {SIZES,LIMIT,probe,plan,family,relabel,powers}=ClockDetective;
const root=fileURLToPath(new URL('../../',import.meta.url));

test('Every raw pair belongs to its representative via an explicit permutation',()=>{
  let pairs=0, classes=0;
  for(const n of SIZES) {
    const rows=family(n);
    const seen=new Set();
    for(const row of rows) {
      classes++;
      for(const {pair,factor} of row.members) {
        const map=Array.from({length:n},(_,i)=>i*factor%n);
        assert.equal(new Set(map).size,n);
        assert.deepEqual(relabel(n,pair,factor),row.jumps);
        assert.deepEqual(powers(n,pair),row.counts);
        assert.ok(!seen.has(pair.join()));
        seen.add(pair.join());
        pairs++;
      }
    }
    const m=Math.floor(n/2);
    assert.equal(seen.size,m*(m-1)/2);
    assert.equal(probe(n,[17]).witness,null);
  }
  assert.equal(classes,216);
  assert.equal(pairs,2596);
});

test('All 8,932 one- and two-length choices and their minimal schedules',()=>{
  let tested=0;
  for(const n of SIZES) {
    const solved=[];
    for(let hi=1;hi<=LIMIT;hi++) for(let lo=0;lo<hi;lo++) {
      const ks=lo?[lo,hi]:[hi], q=probe(n,ks);
      tested++;
      const equal=[];
      for(let i=0;i<q.readings.length;i++) for(let j=0;j<i;j++) {
        const a=q.readings[j],b=q.readings[i];
        if(a.counts.join()===b.counts.join())equal.push([a.jumps,b.jumps]);
      }
      if(equal.length) {
        const w=q.witness;
        assert.deepEqual(equal[0],[w.left,w.right]);
        assert.notEqual(...w.splitCounts);
        for(let k=1;k<w.splitAt;k++) assert.equal(powers(n,w.left)[k],powers(n,w.right)[k]);
      } else {assert.equal(q.witness,null);solved.push(ks);}
    }
    for(const cap of [1,2]) assert.deepEqual(plan(n,cap).steps,solved.find(x=>x.length<=cap));
  }
  assert.equal(tested,8932);
  for(const [n,ks] of [[25,[7,7]],[25,[0]],[9,[3,7,21]],[21,[]],[11,[true]],[20,[3]],[53,[7]]]) {
    assert.throws(()=>probe(n,ks));
  }
  assert.throws(()=>plan(9,3));
});

test('Python binomial counts agree with every JavaScript entry and both optimizers',()=>{
  const src=[
    'import json',
    'from atlas.echo.dials import SIZES, LIMIT, probe, plan',
    'print(json.dumps([[n, [probe(n,k) for k in range(1, LIMIT+1)],',
    '   [plan(n,b)["steps"] for b in (1,2)]] for n in SIZES]))'
  ].join('\n');
  const exe=process.env.ATLAS_PYTHON || (process.platform==='win32'?'python':'python3');
  const r=spawnSync(exe,['-B','-c',src],{cwd:root,encoding:'utf8',windowsHide:true,maxBuffer:3000000});
  assert.equal(r.status,0,r.stderr||String(r.error));
  const table=JSON.parse(r.stdout);
  assert.equal(table.length,SIZES.length);
  for(const [n,qs,optimal] of table) {
    for(const q of qs) assert.deepEqual(q,probe(n,q.steps));
    assert.deepEqual(optimal,[plan(n,1).steps,plan(n,2).steps]);
  }
});

test('All 406 cross-size tests and 127 counterexamples agree with independent binomial sums',()=>{
  const {sweep,horizon,piles}=ClockDetective;
  const src=[
    'import json',
    'from atlas.echo.dials import candidates, sweep, horizon',
    'print(json.dumps([[sweep(*ks) for ks in candidates(2)],',
    '   [horizon(i) for i in range(127)]]))'
  ].join('\n');
  const exe=process.env.ATLAS_PYTHON || (process.platform==='win32'?'python':'python3');
  const r=spawnSync(exe,['-B','-c',src],{cwd:root,encoding:'utf8',windowsHide:true,maxBuffer:8000000});
  assert.equal(r.status,0,r.stderr||String(r.error));
  const [scores,examples]=JSON.parse(r.stdout);
  assert.equal(scores.length,406);
  for(const row of scores) assert.deepEqual(sweep(row.steps),row);
  assert.equal(examples.length,127);
  const bins=piles(127);
  for(const [k,[a,b,c]] of bins.entries()) {
    assert.equal(a+b+c,2n**BigInt(k));
    assert.equal(b-c,[0n,1n,1n,0n,-1n,-1n][k%6]);
  }
  for(const [limit,expected] of examples.entries()) {
    const row=horizon(limit),m=row.splitAt;
    assert.deepEqual(row,expected);
    assert.ok(m>limit && m%6===1 && m>=7 && (m===7 || m-6<=limit));
    assert.deepEqual(row.splitCounts,bins[m].slice(1).map(x=>String(2n*x)));
    assert.equal(row.tiedCounts.length,m);
  }
  for(const bad of [-1,127,1.5,null,true,'7',NaN,Infinity]) assert.throws(()=>horizon(bad));
  for(const bad of [-1,128,false,'6']) assert.throws(()=>piles(bad));
  for(const bad of [[7,7],[0],[29],[true,17],[],null]) assert.throws(()=>sweep(bad));
});
