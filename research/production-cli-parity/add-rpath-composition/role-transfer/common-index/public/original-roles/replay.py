"""Verify original per-role ADD qualifications against the bound b606 ordinary command."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
SHARED=HERE.parents[3]/'checked-set-retry/source-caller'
BASE=['NoteMemoryView','ProgramBacking','AllocationBacking','OSPathFrame','RelocationFields','DirectRetention']
NEW=['IndexWindows','Original','Source','StoredSource','SourceCases','Actual','Inspect','Run']
FLAGS=['-DwarningAsError=true','-DmaxHeartbeats=200000']
def digest(b):return hashlib.sha256(b).hexdigest()

def closure(g,roots):
    seen=set();q=list(roots)
    while q:
        x=q.pop()
        if x not in seen:seen.add(x);q.extend(g[x]['direct'])
    return seen

def run(sdk,product,stage):
    assert not (stage/'IndexWindows.lean').exists()
    parent=json.load(gzip.open(HERE.parent/'bindings.json.gz'))
    assert parent['product']=='b606a959db75f4c44739d6dd11e731a17c3d1bbc'
    g=parent['roster'];nodes=closure(g,['Patchelf.CLI.Flags'])
    assert len(nodes)==145
    for n in nodes:
        root=product/n.replace('.','/');r=g[n]
        for ext,sha in [('.lean',r['source']),*r['facets'].items()]:
            assert digest(root.with_suffix(ext).read_bytes())==sha,(n,ext)
    env=os.environ|{'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,[stage,product]))}
    for key in ['LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG']:env.pop(key,None)
    files=runpy.run_path(str(SHARED/'replay.py'))['lower']()
    for n in BASE:(stage/(n+'.lean')).write_bytes(files[n])
    for n in NEW:shutil.copyfile(HERE/(n+'.lean'),stage/(n+'.lean'))
    new={}
    for n in BASE+NEW:
        file=stage/(n+'.lean')
        sp.run([sdk/'lean',*FLAGS,'-o',n+'.olean',file.name],cwd=stage,env=env,check=True)
        imps=sp.check_output([sdk/'lean','--deps',file.name],cwd=stage,env=env,text=True).splitlines()
        direct=sorted({'.'.join(Path(p).relative_to(q).with_suffix('').parts) for p in imps
                       for q in (stage,product) if Path(p).is_relative_to(q)})
        new[n]={'direct':direct,'source':digest(file.read_bytes()),'physical':len(file.read_bytes().splitlines()),
                'facets':{ext:digest(file.with_suffix(ext).read_bytes()) for ext in ['.olean','.olean.private','.olean.server','.ir'] if file.with_suffix(ext).is_file()}}
    sp.run([sdk/'leanchecker','--fresh','StoredSource'],cwd=stage,env=env,check=True)
    # Inspect, SourceCases, Run and Actual each supply 'main', hence audit separately.
    audits={}
    for n in ['Inspect','SourceCases','Run','Actual']:
        (stage/'Audit.lean').write_text('import '+n+'\nimport Lean\nopen Lean Elab Command\nrun_elab do\n'
            '  let e ← getEnv\n  let mut count := 0\n  for (name,_) in e.constants.toList do\n'
            '    let some i := e.getModuleIdxFor? name | continue\n    if ['+','.join('`'+i for i in BASE+NEW)+'].contains e.header.moduleNames[i]! then\n'
            '      let a ← Lean.collectAxioms name\n      unless a.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{name} {a}"\n'
            '      count := count+1\n  logInfo m!"std3 {count}"\n')
        audits[n]=sp.check_output([sdk/'lean',*FLAGS,'Audit.lean'],cwd=stage,env=env,text=True).strip()
    b=stage/'dsos';runpy.run_path(str(HERE.parent.parent/'replay.py'))['generate'](b)
    raw=(b/'aligned').read_bytes();make=runpy.run_path(str(HERE/'alias.py'))['build']
    for off in [0,1]:(b/('alias'+str(off))).write_bytes(make(raw,off))
    runs={}
    for n in ['aligned','alias0','alias1','missing']:
        src=b/n;out=stage/(n+'.result');bare=stage/(n+'.raw')
        # glibc interprets $ORIGIN using the candidate's directory.
        shutil.copyfile(b/'libpkgdep.so',stage/'libpkgdep.so')
        def execute(args):
            k=sp.run([sdk/'lean','--run',*map(str,args)],cwd=stage,env=env,capture_output=True,text=True)
            return [k.returncode,k.stdout.strip().splitlines(),k.stderr.strip().splitlines()]
        proven=execute(['Actual.lean',src,out]);provenSHA=digest(out.read_bytes()) if out.exists() else None
        bound=execute(['SourceCases.lean',src,stage/(n+'.roles')])
        inspected=execute(['Inspect.lean',src,bare]);rawSHA=digest(bare.read_bytes()) if bare.exists() else None
        out.write_bytes(b'sentinel')
        cli=execute(['Run.lean','--add-rpath','x','--output',out,src])
        publicSHA=digest(out.read_bytes())
        def observed(path):
            code="import ctypes as c,sys; print(c.c_ubyte.in_dll(c.CDLL(sys.argv[1]),'value').value)"
            return int(sp.check_output([sys.executable,'-IS','-c',code,path],env=env,text=True))
        obs=([observed(src),observed(bare),observed(out) if cli[0]==0 else None] if n.startswith('alias') else None)
        runs[n]={'source':digest(src.read_bytes()),'certified':provenSHA,'raw':rawSHA,'published':publicSHA,
            'qualification':proven,'role-readings':bound,'lower':inspected,'command':cli,'native-object':obs}
    rows=g|new
    def cost(ns):
        x=closure(rows,ns);return [len(x),sum(rows[i]['physical'] for i in x),sum(len(rows[i]['direct']) for i in x)]
    return {'product':parent['product'],'sdk':digest((sdk/'lean').read_bytes()),'modules':new,'audit':audits,'cases':runs,
            'cost':{label:cost(names) for label,names in [('initial Flags',['Patchelf.CLI.Flags']),('receipt',['StoredSource']),
                      ('all proof and controls',['StoredSource','Inspect','SourceCases','Run','Actual']),
                      ('b606 native Main and proof/controls',['Patchelf.Main','Inspect','SourceCases','Run','Actual'])]}}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('sdk',type=Path);ap.add_argument('product',type=Path);a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-add-origin-') as t:
        r=run(a.sdk.resolve(),a.product.resolve(),Path(t))
        assert r==json.loads((HERE/'verified.json').read_text())
        print(r['cost'])
