"""Compile only the registered reader/policy/Run that differ on the two frozen dispatchers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def build(work, sdk, registered, checked, first):
    parent=HERE.parents[1]
    old=json.loads(gzip.decompress((parent.parent/'bindings.json.gz').read_bytes()))['modules']
    old.update(json.loads((parent/'verified.json').read_bytes())['bindings']['addedLeaves'])
    core=json.loads(gzip.decompress((HERE.parent/'bindings.json.gz').read_bytes()))['checked']['rebuilt']
    first_graph=json.loads((parent/'ordinary-first/bindings.json').read_bytes())['changedAndTest']
    expected=json.loads((HERE/'bindings.json').read_bytes())
    for kind,lower,initial in [('joint',checked,old|core),('precommit',first,old|first_graph)]:
        stage=work/kind
        stage.mkdir(parents=True)
        change=(['Apply'] if kind=='precommit' else [])+['WindowPolicy','Run']
        visited=set()
        def bind(name):
            if name in visited:return
            row=initial[name]
            for dep in row['direct']:bind(dep)
            rel=Path(*name.split('.'))
            dest=stage/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            for ext,h in row['facets'].items():
                f=(lower/rel).with_suffix(ext)
                assert digest(f)==h,(name,ext)
                if name not in change: dest.with_suffix(ext).symlink_to(f.resolve())
            visited.add(name)
        bind('Run')
        assert len(visited)==153
        for n in change:
            src=(checked if n=='Apply' or n=='WindowPolicy' else registered)/(n+'.lean')
            shutil.copyfile(src,stage/(n+'.lean'))
        env=dict(os.environ,LEAN_PATH=str(stage),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def cmd(*args):
            subprocess.run(args,cwd=stage,env=env,check=True,stdout=subprocess.PIPE)
        cmd('patch','-p0','-s','-i',HERE/'rows.patch')
        for n in change:
            cmd(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
            row=(expected[kind]['changed'] if kind=='precommit' else expected[kind]['rebuilt'])[n]
            assert digest(stage/(n+'.lean'))==row['source'] and digest(stage/(n+'.olean'))==row['facets']['.olean']
        # Prior typed callback fixed from the earlier actual registered signature.
        prior=(registered/'WindowPolicy.lean').read_text()
        (stage/'PriorChoice.lean').write_text('import WindowPolicy\nopen Patchelf Elf ClassView CLI\nnamespace Prior\n'+prior[prior.index('def windowChoice'):]+'end Prior\n')
        for n in ['PriorChoice','JointLaws','AcceptedOffer']:
            if n!='PriorChoice':shutil.copyfile(HERE/(n+'.lean'),stage/(n+'.lean'))
            cmd(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        for n in ['Run','JointLaws','AcceptedOffer']:cmd(sdk/'leanchecker',n)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['work','sdk','registered','checked','precommit']:p.add_argument(name,type=Path)
    a=p.parse_args()
    build(*(getattr(a,n).resolve() for n in ['work','sdk','registered','checked','precommit']))
