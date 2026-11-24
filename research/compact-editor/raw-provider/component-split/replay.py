"""Rebuild one pinned compiler's pair, check the original proof clients, and time real edits."""
import argparse
import ast
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from timing import measurements

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
BASE = 'd551bde9a5b7e65c0b33d52d09c54bf9569b2baf'
BAT = {False:'756e3321fd3b02a85ffda19fef789916223e578c',True:'4af7237d146261353907b06a01b6f3fc06cfa067'}

def run(args,cwd,**kw):
    return subprocess.run(args,cwd=cwd,check=True,**kw)

def patch(file,cwd):
    with file.open('rb') as f:
        run(['patch','--batch','--fuzz=0','-p1'],cwd,stdin=f)

def archive(repo,rev,target,*paths):
    with tempfile.TemporaryFile() as f:
        run(['git','archive',rev,*paths],repo,stdout=f)
        f.seek(0)
        run(['tar','-x'],target,stdin=f)

def file_laws(stage,work,rc):
    repeat=REPO/'research/compact-editor/resolution-note/repeat'
    files=stage/'laws'
    files.mkdir()
    mods=['OneInput','Snapshot','Published','FlagFile','ClearedWord']
    for name in mods:
        src=repeat if name in mods[:3] else repeat.parents[1]/('package-options' if name=='FlagFile' else 'clear-version')
        data=run(['git','show',BASE+':'+str((src/(name+'.lean')).relative_to(REPO))],REPO,capture_output=True).stdout
        (files/(name+'.lean')).write_bytes(data)
    for name in ['multi-input','clear-nodeflib','one-input']:
        data=run(['git','show',BASE+':'+str((repeat/(name+'.patch')).relative_to(REPO))],REPO,capture_output=True).stdout
        run(['patch','--batch','--fuzz=0','Published.lean'],files,input=data)
    if rc: patch(HERE/'file-proofs.patch',files)
    local=stage/'.lake/build/lib/lean'
    deps=work/'batteries/.lake/build/lib/lean'
    paths=[files,local,deps]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    for m in mods:
        run(['lean','-DmaxHeartbeats=200000','-o',m+'.olean',m+'.lean'],files,env=env)

def replay(work,args,rc):
    bat=work/'batteries'
    bat.mkdir()
    archive(args.batteries,BAT[rc],bat)
    meta=work/'meta'
    (meta/'Batteries/Tactic').mkdir(parents=True)
    name='Batteries/Tactic/OpenPrivate'
    shutil.copyfile(bat/(name+'.lean'),meta/(name+'.lean'))
    facet = bat/'.lake/build/lib/lean'/(name+'.olean')
    facet.parent.mkdir(parents=True,exist_ok=True)
    run(['lean','-o',facet,name+'.lean'],meta)
    archive(REPO,BASE,work,'editor')
    scan=work/'scan'
    (work/'editor').rename(scan)
    split=work/'split'
    shutil.copytree(scan,split)
    patch(HERE/'split.patch',split)
    if rc:
        src=split/'Editor/SearchPath.lean'
        src.write_text(src.read_text().replace('Batteries.Data.List.Basic','Init.Data.List.SplitOn.Basic'))
    else:
        cfg=split/'lakefile.lean'
        cfg.write_text(cfg.read_text().replace('open Lake DSL System','open Lake DSL System\n\nrequire batteries from "../batteries"'))
        run(['lake','update','batteries'],split)
    receipt=json.loads(gzip.decompress((HERE/'receipt.json.gz').read_bytes()))
    oracle=[]
    for k in range(7):
        for raw in itertools.product((0,47,58,255),repeat=k):
            path=bytes(raw)
            ds=path.split(b':') if path else []
            oracle.extend([list(map(list,ds[:-1] if path.endswith(b':') else ds)),list(map(list,ds))])
    for tree in [scan,split]:
        if rc:
            patch(HERE/'migration.patch',tree)
            (tree/'lean-toolchain').write_text('leanprover/lean4:v4.36.0-rc2\n')
        shutil.copyfile(HERE/'Bench.lean',tree/'Bench.lean')
        with (tree/'lakefile.lean').open('a') as f: f.write('lean_exe bench where root := `Bench\n')
        run(['lake','build','patchelf','bench','Editor.DynamicPrefixProof'],tree)
        binary=tree/'.lake/build/bin/patchelf'
        print(f'{tree.name} native sha256 {hashlib.sha256(binary.read_bytes()).hexdigest()}',flush=True)
        file_laws(tree,work,rc)
        values=run(['lake','env','lean','--run',HERE/'Matrix.lean'],tree,capture_output=True,text=True).stdout
        assert list(map(ast.literal_eval,values.splitlines()))==oracle
        for case,record in receipt['same_failing_inputs'].items():
            data=gzip.decompress((HERE/f'case-{case}.elf.gz').read_bytes())
            assert hashlib.sha256(data).hexdigest()==record['source']
            target=tree/'replayed-app'
            target.write_bytes(data)
            p=subprocess.run([tree/'.lake/build/bin/patchelf',*record['args'],target],capture_output=True)
            assert [p.returncode,p.stdout.decode(),p.stderr.decode(),target.read_bytes()==data]==record['all_four']
    if args.save_pair:
        args.save_pair.mkdir(parents=True,exist_ok=True)
        for tree in [scan,split]:
            shutil.copy2(tree/'.lake/build/bin/patchelf',args.save_pair/tree.name)
    print(json.dumps(measurements([scan,split]),indent=2))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    parser.add_argument('--save-pair',type=Path,help='keep copies of the native scan and split commands for upstream suite tests')
    args=parser.parse_args()
    version=subprocess.check_output(['lean','--version'],text=True)
    assert any(v in version for v in ['version 4.29.1,','version 4.36.0-rc2,']),version
    with tempfile.TemporaryDirectory(prefix='component-split-') as tmp:
        replay(Path(tmp),args,'4.36.0-rc2' in version)
