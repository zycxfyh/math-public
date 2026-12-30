import {test} from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import '../lights/engine.js';

const {bits,levels,rules,byBoard,orbits,close,explain,state,record,hint,rotate,bonusPairs}=LightBoard;
const root=fileURLToPath(new URL('../../',import.meta.url));

test('Every rectangle, every closure, symmetry orbit and bonus start agree with Python',()=>{
  const src=[
    'import json',
    'from atlas.lights.puzzle import classes, catalog, close, solutions, play, code, bits, hint',
    'def example(s):',
    '    a,b = solutions(s)[0]',
    '    return [play(code(s),bits(a),bits(b)), hint(code(s),bits(a),[])]',
    'print(json.dumps([list(classes().values()), [close(s) for s in range(65536)],',
    '    [[s,pair,solutions(s)] for s,pair in catalog().items()], [example(s) for s in classes()]]))'
  ].join('\n');
  const exe=process.env.ATLAS_PYTHON || (process.platform==='win32'?'python':'python3');
  const r=spawnSync(exe,['-B','-c',src],{cwd:root,encoding:'utf8',windowsHide:true,maxBuffer:4000000});
  assert.equal(r.status,0,r.stderr||String(r.error));
  const [groups,closures,boards,starts]=JSON.parse(r.stdout);
  assert.deepEqual(groups,orbits);
  assert.equal(byBoard.size,4080);
  assert.equal(rules.length,400);
  assert.equal(closures.length,65536);
  for(const [i,n] of closures.entries())assert.equal(close(i),n);
  let count=0;
  for(const [s,[x,y],solutions] of boards) {
    const pairs=solutions.flatMap(([a,b])=>[[a,b],[b,a]]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    assert.deepEqual(bonusPairs(s),pairs);
    for(const [a,b] of pairs) {
      const p=state(s,a,b);
      assert.ok(p.bonus&&p.solved);
      assert.deepEqual([p.x,p.y].sort((a,b)=>a-b),[x,y]);
      const other=rotate(p);
      assert.ok(other.bonus);
      assert.deepEqual(rotate(other,-1),p);
      const part=state(s,a);
      assert.deepEqual(rotate(rotate(part),-1),part);
      assert.equal(bits(rotate(part).missing).length,bits(part.missing).length);
      count++;
    }
  }
  assert.equal(count,16800);
  for(const [i,[row,next]] of starts.entries()) {
    const mask=pts=>pts.reduce((m,j)=>m|1<<j,0);
    const a=mask(row.pins.a),b=mask(row.pins.b);
    assert.deepEqual(record(state(levels[i],a,b)),row);
    assert.deepEqual(hint(state(levels[i],a)),next);
  }
});

test('A pin added outside the target is rejected. Every automatic step uses four equal coordinate sums',()=>{
  for(const args of [[0x357,8,0],[0x357,1,1],[0x357,true],[0x357,0,0x57],
    [0x357,0,65536],[0x357,-1],[0x357,2.5],[0x1234,0,1],[0xffff,1]]) {
    assert.throws(()=>state(...args));
  }
  for(let a=0;a<65536;a++) {
    if(bits(a).length>4)continue;
    let on=a;
    for(const step of explain(a)) {
      assert.equal(on&step.need,step.need);
      assert.equal(on&step.add,0);
      for(const k of [1,2,4,8]) {
        assert.equal((step.x&k)+(step.y&k),(step.z&k)+(step.out&k));
      }
      on|=step.add;
    }
    assert.equal(on,close(a));
  }
  assert.deepEqual(record(state(0x357,7)).spill,[3]);
  assert.equal(close(0x69),0x69);
});

test('Every valid partial position on each representative can be repaired in exactly the advertised edits',()=>{
  let checked=0;
  for(const s of levels) {
    for(let a=s;;a=(a-1)&s) {
      if(bits(a).length<=4)for(let b=s^a;;b=(b-1)&(s^a)) {
        if(bits(b).length<=4) {
          const p=state(s,a,b),move=hint(p);
          if(p.bonus)assert.equal(move.edits,0);
          else {
            const bit=1<<move.lamp;
            const next=state(s,move.color==='a'?a^bit:a,move.color==='b'?b^bit:b);
            assert.equal(move.operation,p[move.color]&bit?'remove':'add');
            assert.equal(hint(next).edits,move.edits-1);
          }
          checked++;
        }
        if(!b)break;
      }
      if(!a)break;
    }
  }
  console.log('Valid partial positions checked:',checked);
  assert.ok(checked>180000);
});
