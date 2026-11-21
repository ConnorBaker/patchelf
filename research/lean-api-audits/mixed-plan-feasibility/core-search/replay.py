"""Replay the changed 62-module product cut, its supplied-witness proof and the historical equality."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
old, new = '87a36c08603b3eb9d66351c56a867c80dec9245e','625cb05dc30527de7400a82997c75941fe746396'
cli = argparse.ArgumentParser(description=__doc__)
for arg in ('repo','sdk','lower'): cli.add_argument(arg,type=Path)
cli.add_argument('--release-prefix',action='store_true',help='Check the variant that releases visited left choices')
opt = cli.parse_args()
if opt.release_prefix: new='7400b8e259aa272b3729b39881e4440e9bcbbdc0'
def adapt(s):
    if not opt.release_prefix: return s
    return (s.replace('p.projected src','p.m.projected p.areas src')
             .replace('MixedPathChoices.assignment?', 'OccurrenceMaterials.assignment?')
             .replace('p.assignment? src','p.m.assignment? p.areas p.reads src'))

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(rev,path): return subprocess.check_output(['git','-C',opt.repo,'show',rev+':'+path])
module = 'Patchelf.Elf.MixedPathSpelling'
rel = Path(*module.split('.')).with_suffix('.lean')
before = json.loads(gzip.decompress((here.parent/'lower.json.gz').read_bytes()))
after = json.loads(gzip.decompress((here/('checker-roles.json.gz' if opt.release_prefix else 'checker.json.gz')).read_bytes()))
source = blob(old,'lean/'+str(rel)).decode()
start = source.index('def mixedPathPlan ')
stop = source.index('\ndef mixedPathSpelling ',start)
bound = 'import '+module+'\nnamespace Patchelf.Elf.NeededReplacement.SearchComparison\nopen ClassView StoredNeeded MappedRequirements\n'
bound += source[start:stop].replace('def mixedPathPlan ','def historical ')+'\nend Patchelf.Elf.NeededReplacement.SearchComparison\n'
with tempfile.TemporaryDirectory(prefix='mixed-core-search-') as tmp:
    root=Path(tmp)
    prior,selected=root/'prior',root/'candidate'
    prior.mkdir();selected.mkdir()
    for where in (prior,selected):
        for k,r in before.items():
            f=Path(*k.split('.')).with_suffix('.lean')
            base=opt.lower/f
            assert digest(base)==r['source'] and digest(base.with_suffix('.olean'))==r['artifact'],k
            assert all(before[d]['artifact']==h for d,h in r['deps'].items())
            dst=where/f
            dst.parent.mkdir(parents=True,exist_ok=True)
            if where==selected and k==module:
                dst.write_bytes(blob(new,'lean/'+str(f)))
                continue
            for ext in ('.lean','.olean','.olean.private','.olean.server','.ir'):
                p=base.with_suffix(ext)
                if p.exists(): dst.with_suffix(ext).symlink_to(p.resolve())
        (where/'Historical.lean').write_text(bound)
    def tool(where,*args):
        env=dict(os.environ,PATH=str(opt.sdk)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(where))
        return subprocess.run(args,cwd=where,env=env,check=True)
    # Keep the historical loop proof at its original source. Only bind its existing
    # factor and scan equations to the new record and the identical old entry.
    old_proof = runpy.run_path(str(here.parent/'replay.py'))['materialize'](source)
    old_part = old_proof[old_proof.index('def scan '):old_proof.index('theorem sufficient')]
    old_part = old_part.replace('mixedPathPlan src text pairs s = (inputs src text pairs s',
                                'historical src text pairs s = (mixedPathChoices src text pairs s')
    old_part = old_part.replace('unfold mixedPathPlan inputs','unfold historical mixedPathChoices')
    comparison = ('import Historical\nnamespace Patchelf.Elf.NeededReplacement.SearchComparison\n'
                  'open ClassView StoredNeeded MappedRequirements\nabbrev Input := MixedPathChoices\n'
                  + old_part + (here/'Same.lean.in').read_text())
    (selected/'Comparison.lean').write_text(adapt(comparison))
    for directory,leaves in [(prior,['Historical','Binding']), (selected,[str(rel.with_suffix('')),'Feasible','Check','Historical','Comparison'])]:
        for n in leaves:
            if (here/(n+'.lean')).is_file(): (directory/(n+'.lean')).write_text(adapt((here/(n+'.lean')).read_text()))
            tool(directory,'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        tool(directory,'leanchecker',leaves[-1])
    tool(selected,'leanchecker','Check')
    for k,r in after.items():
        f=selected/Path(*k.split('.')).with_suffix('.lean')
        assert digest(f)==r['source'] and digest(f.with_suffix('.olean'))==r['artifact']
        assert all(after[d]['artifact']==h for d,h in r['deps'].items())
    path='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
    with tarfile.open(fileobj=io.BytesIO(blob('7cbfc816fe0e4441d53f39149a01c780f62cddaf',path))) as tar:
        one=tar.extractfile('one').read()
    assert hashlib.sha256(one).hexdigest()=='654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3'
    b=bytearray(one.replace(b'$ORIGIN/a\0',b'$ORIGIN/b\0'))
    for name,edit in [('both-b',None),('busy',(0x4064,31)),('allbusy',(0x4054,8))]:
        if edit:struct.pack_into('<I',b,*edit)
        (selected/name).write_bytes(b)
    (selected/'Cases.lean').write_text(adapt((here/'Cases.lean').read_text()))
    env=dict(os.environ,LEAN_PATH=str(selected))
    out=subprocess.check_output([opt.sdk/'lean','-DwarningAsError=true','Cases.lean'],cwd=selected,env=env)
    assert out==(here.parent/'cases.log').read_bytes()
    print('6 supplied and actually materially different later assignments; 18 invalid certificates rejected')
