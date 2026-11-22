"""Compare exact 4.29.1 source-declaration reduction with the sealed array solver."""
import argparse, gzip, hashlib, json, os, re, resource, shutil, subprocess, tempfile
from pathlib import Path
from imports import PIN, count
HERE=Path(__file__).resolve().parent
P=HERE.parent
def read(path): return json.loads(path.read_bytes())
def run(w,sdk,mathlib,full,native):
    info=read(P/'result.json')
    sha=lambda b: hashlib.sha256(b).hexdigest()
    assert sha((sdk/'lean').read_bytes())==info['sdk']
    source=subprocess.check_output(['git','-C',mathlib,'show',PIN+':Mathlib/Data/List/Infix.lean']).decode()
    body='\n'.join(source.splitlines()[132:139])+'\n'
    assert body.startswith('instance decidableInfix') and body.rstrip().endswith('infix_cons_iff.symm')
    env=os.environ|{'LEAN_PATH':str(w)+(os.pathsep+full if full else ''),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    compile=lambda n: subprocess.check_output([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=w,env=env)
    if not full:
        # Retain the actual qualified declaration name and its source exactly.
        name='Mathlib/Data/List/Infix'
        f=w/(name+'.lean');f.parent.mkdir(parents=True);f.write_text('namespace List\n'+body+'end List\n')
        compile(name)
    for n in ['FileByte','Infix','DirectMathlib','Agreement','Bench']:
        src=(P if n in ['FileByte','Infix'] else HERE)/(n+'.lean')
        if n in ['FileByte','Infix']: assert sha(src.read_bytes())==info['sources'][n]['source']
        shutil.copyfile(src,w/src.name)
        log=compile(n)
        assert b'sorryAx' not in log
    subprocess.run([sdk/'leanchecker','--fresh','Agreement'],cwd=w,env=env,check=True)
    if native:
        if full: raise ValueError('microbenchmark builds only the isolated declaration')
        modules=['Mathlib/Data/List/Infix','FileByte','Infix','DirectMathlib','Agreement','Bench']
        for n in modules:
            subprocess.check_output([sdk/'lean','-c',n+'.c',n+'.lean'],cwd=w,env=env)
        subprocess.run([sdk/'leanc','-O2',*(n+'.c' for n in modules),'-o','bench'],cwd=w,env=env,check=True)
    fixture=json.loads(gzip.decompress((P.parents[1]/'verified.json.gz').read_bytes()))
    last=Path(fixture['registered']['last31-mask255']['output'])
    packages=read(P.parent/'results.json')
    cases=[('last31',last,456,191,51)]
    for short,answer in [('bare',0),('name',None)]:
        rec=packages[short+'-True']; nar=w/(short+'.nar')
        nar.write_bytes(subprocess.check_output(['nix-store','--dump',rec['package']]))
        assert sha(nar.read_bytes())==rec['narSHA256']
        cases.append((short,nar,720,8,answer))
    assert sha(last.read_bytes())==info['cases']['last31']['input']
    # A small prefix of that same ELF keeps the executable reference check in range.
    small=w/'first1024';small.write_bytes(last.read_bytes()[:1024])
    cases.insert(0,('small',small,456,191,51))
    rows={}
    for case,path,i,mask,want in cases:
        rows[case]={}
        for mode,osKB,leanKB in [('math',8192,None),('math',8192,131072),('math',131072,131072),
                                 ('direct',8192,None),('solve',8192,None)]:
            def setup():
                resource.setrlimit(resource.RLIMIT_CORE,(0,0))
                resource.setrlimit(resource.RLIMIT_STACK,(osKB*1024,resource.getrlimit(resource.RLIMIT_STACK)[1]))
            cmd=[sdk/'lean']+([f'--tstack={leanKB}'] if leanKB else [])+[
                '--run','Bench.lean',mode,path,info['key'],str(i),str(mask)]
            proc=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True,preexec_fn=setup,timeout=90)
            frames=re.findall(r'^#\d+ List.decidableInfix\._redArg$',proc.stderr,re.M)
            if mode=='math' and case!='small' and osKB==8192:
                assert proc.returncode==1 and len(frames)>1000 and 'deep recursion' in proc.stderr
                row=dict(exit=1,recursiveFrames=len(frames))
            else:
                assert proc.returncode==0,proc.stderr[:200]
                val,ns=proc.stdout.strip().rsplit(' ',1)
                assert val==('none' if want is None else f'(some {want})'),val
                row=dict(exit=0,answer=want,nanoseconds=int(ns))
            rows[case][f'{mode}-os{osKB}-lean{leanKB}']=row
        if native:
            for mode in ['math','direct','solve']:
                proc=subprocess.run([w/'bench',mode,path,info['key'],str(i),str(mask)],cwd=w,env=env,
                    capture_output=True,text=True,timeout=90,check=True,
                    preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_STACK,
                        (8192*1024,resource.getrlimit(resource.RLIMIT_STACK)[1])))
                val,ns=proc.stdout.strip().rsplit(' ',1)
                assert val==('none' if want is None else f'(some {want})')
                rows[case]['native-'+mode]=dict(exit=0,answer=want,nanoseconds=int(ns))
    return dict(instanceSHA256=sha(body.encode()),importMode='full' if full else 'exact declaration',
                sourceImports=count(mathlib),results=rows)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk_bin',type=Path);ap.add_argument('mathlib_git',type=Path)
    ap.add_argument('--native',action='store_true',help='Also compile the tiny isolated comparison with the existing SDK')
    ap.add_argument('--mathlib-lean-path',help='Complete precompiled 4.29.1 Mathlib LEAN_PATH, when present')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='math-infix-replay-') as d:
        result=run(Path(d),args.sdk_bin.resolve(),args.mathlib_git.resolve(),args.mathlib_lean_path,args.native)
    print(json.dumps(result,indent=2))
