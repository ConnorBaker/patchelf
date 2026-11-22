import ctypes
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent/'replay.py'))
DISPATCH = PARENT['DISPATCH']
KEY, PREFIX = PARENT['KEY'], PARENT['PREFIX']
GLIBC = 'nhphqkv18x8fpf3flz0bsm1h554pawn7'
OLDPATH = '/nix/store/'+GLIBC+'-glibc-2.44-57/lib'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def exercise(sdk, tier, work):
    files = work/'files'
    two = PARENT['fixtures'](files)
    run = tier/'Run.lean'
    env = os.environ | {'LEAN_PATH':str(tier),'PATH':str(sdk)+':'+os.environ['PATH']}
    for key in ['LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG']:
        env.pop(key,None)
    provider = json.loads((PARENT['SCHEDULE'].parent/'installed-provider.json').read_text())['results']
    installed = Path(provider['original']['registered'])/'libz.so.1'
    assert digest(installed.read_bytes()) == provider['original']['sha256']
    binary = files/'prefix-glibc.so'
    sp.run(['ld','-s','-shared','--hash-style=gnu','-soname',PREFIX,'-rpath',PREFIX+':'+OLDPATH,
            files/'prefix.o','-o',binary],check=True)
    cases = []
    for name,src,txt,va,mask in [('prefix',files/'prefix.so',PREFIX,580,255),
                                 ('two',two,'sampled',4194624,255),
                                 ('satisfied',files/'pkg/both.so','sampled',4194624,255),
                                 ('installed',installed,'$ORIGIN/new',330925,191),
                                 ('separated',files/'separated.so','$ORIGIN/new',482,191)]:
        for mode in ['default','fallback','veto','unused']:
            cases.append((name+'-'+mode,run,[mode,src,None,txt,KEY,va,mask],src))
    for key,mode in [(KEY,'fallback'),(GLIBC,'fallback'),(KEY,'default'),(KEY,'veto')]:
        cases.append(('glibc-'+key[:4]+'-'+mode,run,[mode,binary,None,PREFIX,key,580,255],binary))
    for mode in ['rows','default','decline','veto','window']:
        cases.append(('no-clobber-'+mode,tier/'TypedRun.lean',[mode,'preserve',two,None,'sampled',KEY,4194624,255],two))

    def test(case):
        label,client,args,src=case
        d=work/label
        d.mkdir()
        if label.startswith('installed-'):
            for sub in ['old','new']: shutil.copytree(src.parent/sub,d/sub)
        dest=d/('libz.so.1' if label.startswith('installed-') else 'out.so')
        dest.write_bytes(b'sentinel')
        dest.chmod(0o755)
        before=src.read_bytes()
        cmd=[sdk/'lean','--run',client]+[dest if a is None else str(a) for a in args]
        p=sp.run(cmd,cwd=src.parent,env=env,text=True,capture_output=True)
        out=dest.read_bytes()
        assert p.returncode in (0,1) and (p.returncode==0)==(out!=b'sentinel') and src.read_bytes()==before
        item=dict(source=digest(before),output=digest(out),bytes=len(out),status=p.returncode,
                  stdout=p.stdout,stderr=p.stderr.replace(str(src),'SOURCE').replace(str(dest),'DEST'))
        if p.returncode==0:
            if src==two or src.name=='both.so':
                item['provider']=json.loads(sp.check_output([sys.executable,DISPATCH/'package.py',dest],cwd=src.parent))['provider']
                assert item['provider']==99
            elif label.startswith('installed-'):
                loader=runpy.run_path(str(PARENT['SCHEDULE'].parent/'installed-provider.py'))['load']
                obs=json.loads(loader(dest,330925).stdout)
                assert obs==provider[args[0]]['native']
                item['provider']=obs['provider']
            elif label.startswith(('glibc-','prefix-')):
                item['value']=int(sp.check_output([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).stub())',dest]))
                item['glibcHashInFile']=GLIBC.encode() in out
                assert item['value']==42
        return label,item
    with ThreadPoolExecutor(4) as pool:
        rows=dict(pool.map(test,cases))
    nine_dir=work/'original-nine';nine_dir.mkdir()
    ordinary=runpy.run_path(str(PARENT['ELECTION']/'ordinary.py'))['ordinary']
    nine=ordinary(tier,sdk,files,nine_dir)

    shim=work/'shim';shim.mkdir()
    log=shim/'record'
    fake=shim/'chmod'
    fake.write_text('#!/usr/bin/env python3\nimport os,sys,hashlib\nfrom pathlib import Path\np=Path(sys.argv[-1])\nwith open(os.environ["REC"],"a") as f: print(p.name,hashlib.sha256(p.read_bytes()).hexdigest(),file=f)\np.write_bytes(b"after first write\\n")\nprint("injected chmod failure",file=sys.stderr)\nsys.exit(79)\n')
    fake.chmod(0o755)
    failed={}
    for name,src,client,args in [('first',binary,run,['fallback',binary,None,PREFIX,KEY,580,255]),
                                 ('second',two,tier/'TypedRun.lean',['window','preserve',two,None,'sampled',KEY,4194624,255])]:
        dest=work/name
        q=sp.run([sdk/'lean','--run',client]+[dest if a is None else str(a) for a in args],cwd=src.parent,
                 env=env|{'PATH':str(shim)+':'+env['PATH'],'REC':str(log)},text=True,capture_output=True)
        entries=[line.split()[1] for line in log.read_text().splitlines() if line.startswith(name+' ')]
        assert q.returncode==1 and len(entries)==1 and dest.read_bytes()==b'after first write\n' and 'injected chmod failure' in q.stderr
        assert entries[0]==rows['glibc-sdfj-fallback' if name=='first' else 'no-clobber-window']['output']
        failed[name]=dict(writesObservedAtChmod=entries,stderr=q.stderr,markerRetained=True)
    return dict(originalNine=nine,commands=rows,chmod=failed)
