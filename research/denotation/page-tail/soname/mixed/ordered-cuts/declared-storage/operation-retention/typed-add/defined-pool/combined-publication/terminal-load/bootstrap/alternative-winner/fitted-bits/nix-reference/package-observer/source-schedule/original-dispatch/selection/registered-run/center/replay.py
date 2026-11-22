"""Rebuild both center-domain corrections against the exact registered command."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
parent = runpy.run_path(str(HERE.parent/'replay.py'))
KEYS = parent['ROOTS'] + ['SelectedPackage','Secondary','Canonical']


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def leaf(n):
    return Path(*n.split('.')).with_suffix('.lean')


def build(old, stage, sdk, kind, deep=False):
    bindings = parent['manifest'](HERE.parents[1]/'bindings.json.gz')['modules']
    extra = json.loads((HERE.parent/'verified.json').read_bytes())['bindings']['addedLeaves']
    nodes = bindings | extra
    prior = {n:r.copy() for n,r in nodes.items()}
    changed = ({'Apply','Read','WindowPolicy','Joined','FreeCell','AcquireWindow'}
               if kind=='checked' else {'Run'})
    affected = set(changed)
    while True:
        more = {n for n,r in nodes.items() if affected.intersection(r['direct'])} - affected
        if not more: break
        affected.update(more)
    stage.mkdir()
    env = dict(os.environ, LEAN_PATH=str(stage), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    def cmd(*args):
        p=subprocess.run(args,cwd=stage,env=env,capture_output=True,text=True)
        if p.returncode: raise RuntimeError((args,p.stdout,p.stderr))
        return p.stdout
    for name,r in nodes.items():
        rel=leaf(name)
        (stage/rel).parent.mkdir(exist_ok=True,parents=True)
        original=old/rel
        if original.exists():
            assert sha(original)==r['source'],name
            if name in affected: shutil.copyfile(original,stage/rel)
        for suffix,h in r['facets'].items():
            f=original.with_suffix(suffix); assert sha(f)==h,(name,suffix)
            if name not in affected: (stage/rel).with_suffix(suffix).symlink_to(f)
    cmd('patch','-p0','-s','-i',HERE/(kind+'.patch'))
    rebuilt={}
    def visit(n):
        if n not in affected or n in rebuilt: return
        for dep in nodes[n]['direct']:visit(dep)
        rel=leaf(n);out=rel.with_suffix('.olean');f=stage/rel
        actual=sorted({'.'.join(Path(x).relative_to(stage).with_suffix('').parts) for x in
                       cmd(sdk/'lean','--deps',rel).splitlines() if Path(x).is_relative_to(stage)})
        assert actual==nodes[n]['direct'],(n,actual,nodes[n]['direct'])
        cmd(sdk/'lean','-DwarningAsError=true','-o',out,rel)
        row={'source':sha(f),'physical':len(f.read_bytes().splitlines()),'direct':actual,
             'facets':{'.olean':sha(stage/out)}}
        nodes[n]=row
        rebuilt[n]=row
    for n in sorted(affected):visit(n)
    for n in (['Run','Transaction','Try','AcquireWindow','SelectedPackage','Publication'] if kind=='checked' else ['Run']):
        cmd(sdk/'leanchecker',*(['--fresh'] if deep else []),n)
    if kind=='checked':
        app=(old/'Apply.lean').read_text();policy=(old/'WindowPolicy.lean').read_text()
        command=(old/'Run.lean').read_text().split('def main',1)[1].replace('SourceWindow.observers','Previous.observers')
        (stage/'Previous.lean').write_text('import WindowPolicy\nopen Patchelf Elf ClassView CLI SourceWindow\nnamespace Previous\n'
             +app[app.index('def reading'):app.index('def publish')]+policy[policy.index('def windowChoice'):]+ '\ndef command'+command+'\nend Previous\n')
        shutil.copyfile(HERE/'CenterLaws.lean',stage/'CenterLaws.lean')
        for n in ['Previous','CenterLaws']:
            cmd(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        cmd(sdk/'leanchecker',*(['--fresh'] if deep else []),'CenterLaws')
    costs={k:[parent['cone'](m,rs) for m in [prior,nodes]] for k,rs in
           [('Run',['Run']),('seven',parent['ROOTS']),('all',KEYS)]}
    return {'costs':costs,'rebuilt':rebuilt}


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path);ap.add_argument('registered',type=Path)
    ap.add_argument('--deep',action='store_true',help='check the complete transitive kernels again');ap.add_argument('--work',type=Path);ap.add_argument('--report',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='center-test-') as tmp:
        root=(args.work or Path(tmp)).resolve()
        root.mkdir(exist_ok=True,parents=True)
        result={k:build(args.registered.resolve(),root/k,args.sdk.resolve(),k,args.deep) for k in ['checked','boundary']}
        comparison=json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
        assert result==comparison
        if args.report: args.report.write_text(json.dumps(result,indent=2)+'\n')
        print({k:r['costs'] for k,r in result.items()})
