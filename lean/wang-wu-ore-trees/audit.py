"""Replay a specific proof closure with two external kernels on Windows.

Run in the OreTrees project after lake build, with bin/ from the pinned
toolchain on PATH. No shell, agent, web, or external submission calls.
See also the upstream logs/second-check.sh for the nanoda configuration.
"""
import argparse, hashlib, json, os, subprocess, shutil, sys, time
from pathlib import Path
from collections import Counter

project=Path(__file__).resolve().parent
allow=['propext','Classical.choice','Quot.sound']
names=['LocalTransfer.prescribed','LocalTransfer.extend_two','LocalTransfer.transfer',
       'LocalTransfer.Move.gain','LocalTransfer.move_exists','LocalTransfer.Route.bound','LocalTransfer.bounded_completion','LocalTransfer.Route.charged_work']
denied={'OreTree.exists_spanning_tree','OreTree.complete','OreTree.Mx.spanning',
        'OreTree.exists_low','OreTree.Low','sorryAx','Lean.ofReduceBool','Lean.trustCompiler'}
def require(cond,message):
    if not cond: raise RuntimeError(message)
def sha(f):
    with f.open('rb')as r:return hashlib.file_digest(r,'sha256').hexdigest()
def dump(f,o):
    f.write_text(json.dumps(o,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
def binary(n):
    p=shutil.which(n)
    if p:return p
    sysroot=Path(subprocess.check_output(['lean','--print-prefix'],cwd=project,text=True).strip())
    p=sysroot/'bin'/(n+('.exe' if os.name=='nt' else ''))
    require(p.is_file(),'Missing '+n)
    return str(p)
def scan(export):
    table={0:''}
    kinds=Counter()
    decls={}
    typemap={}
    with export.open('rb')as f:
        for l in f:
            if b'"in":' in l or l.startswith(b'{"in"'):
                x=json.loads(l)
                if 'str' in x:
                    e=x['str'];parent=table[e['pre']]
                    table[x['in']]=(parent+'.' if parent else '')+e['str']
                elif 'num' in x:
                    e=x['num'];table[x['in']]=table[e['pre']]+'.'+str(e['i'])
                continue
            if l.startswith((b'{"thm"',b'{"def"',b'{"axiom"',b'{"opaque"',b'{"quot"',b'{"induct"')):
                x=json.loads(l)
                k=next(iter(x))
                obj=x[k];kinds[k]+=1
                if isinstance(obj,dict) and 'name' in obj:
                    name=table.get(obj['name'],'?')
                    decls[name]=k
                    if name in names:typemap[name]=obj
    return decls,kinds,typemap
def replay(out,exe,args,name,positive=True):
    target=out/(name+'.log')
    start=time.monotonic()
    with target.open('wb')as log:
        rc=subprocess.run([binary(exe),*map(str,args)],cwd=project,stdout=log,stderr=subprocess.STDOUT,timeout=1200).returncode
    msg=target.read_text(encoding='utf8',errors='replace').strip()
    print(name,rc,msg[-255:],flush=True)
    require((rc==0)==positive,'Unexpected result of '+name)
    return dict(returncode=rc,seconds=round(time.monotonic()-start,2),message=msg[-370:])
def audit(out):
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    export=out/'proof.ndjson'
    if (out/'result.json').is_file():
        (out/'result.json').replace(out/'previous-result.json')
    with export.open('wb')as wr:
        subprocess.run([binary('lake'),'env','leanexport','MathResearch','--',*names],
                       cwd=project,stdout=wr,check=True,timeout=600)
    print('Exported bytes',export.stat().st_size,flush=True)
    decls,kinds,tm=scan(export)
    print('Counts',kinds,'Selected declarations',list(tm),flush=True)
    require(all(decls.get(n)=='thm' for n in names),'Export lacks a requested theorem.')
    require(not set(decls).intersection(denied),'Unexpected dependencies: '+str(set(decls).intersection(denied)))
    kernel={}
    for label,axioms in [('nanoda',allow),('without-choice',allow[::2])]:
        statement=out/(label+'-statements.txt')
        statement.write_text('',encoding='utf8')
        conf=dict(export_file_path=str(export),use_stdin=False,num_threads=2,stack_size_bytes=268435456,
            permitted_axioms=axioms,unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
            pp_declars=names,pp_output_path=str(statement),pp_to_stdout=False,print_success_message=True)
        fp=out/(label+'.json')
        dump(fp,conf)
        kernel[label]=replay(out,'nanoda_bin',[fp],label,label=='nanoda')
    require('choice' in (out/'without-choice.log').read_text(errors='replace').lower(),'Negative control rejected for a different reason.')
    kernel['con-ron']=replay(out,'con-ron',['--verified',export],'con-ron')
    require('accepted' in kernel['con-ron']['message'].lower(),'No con-ron acceptance marker.')
    # A type mismatch must fail even when all three standard axioms are allowed.
    bad=out/'wrong-type.ndjson'
    modified=0
    with export.open('rb')as fi, bad.open('wb')as fo:
        for l in fi:
            if l.startswith(b'{"thm"'):
                d=json.loads(l)
                if d['thm']['name']==tm['LocalTransfer.prescribed']['name']:
                    d['thm']['type']=tm['LocalTransfer.extend_two']['type']
                    l=json.dumps(d,separators=(',',':')).encode('ascii')+b'\n'
                    modified+=1
            fo.write(l)
    require(modified==1,'Failed to set up type control.')
    kernel['wrong-type']=replay(out,'con-ron',['--verified',bad],'wrong-type',False)
    report=dict(export_sha256=sha(export),bytes=export.stat().st_size,selected=names,
        declarations_by_kind=dict(kinds),disallowed_names_absent=sorted(denied),kernels=kernel,
        files={str(f.relative_to(project).as_posix()):sha(f)for f in [project/'lean-toolchain',
           project/'lakefile.toml',project/'lake-manifest.json',project/'MathResearch.lean',*sorted((project/'MathResearch').glob('*.lean'))]})
    dump(out/'result.json',report)
    print('Proof replay and negative controls completed.',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=project/'.lake'/'audit')
    audit(p.parse_args().out)
