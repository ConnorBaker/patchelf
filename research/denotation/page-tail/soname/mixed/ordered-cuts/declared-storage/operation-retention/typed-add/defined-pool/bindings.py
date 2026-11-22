"""Bind every project interface in a normal e3ba build and its 18 changed clients."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

candidate='2607c42f2766e0c383776f92eaf287b4c526677c'
parent='e3ba641fd944f9e48de95ee4594f7dac63df1f21'
normal_hash='06064f162625b6bafadb852bf13729f04842e87ae530748f11601e78e57dc851'
def digest(data):
    return hashlib.sha256(data).hexdigest()

def audit(repo,cli,normal_path,base,upper,source,sdk):
    assert digest(normal_path.read_bytes())==normal_hash
    normal=json.load(gzip.open(normal_path))
    assert normal['source']==parent and normal['sdk']['lean']==digest((sdk/'lean').read_bytes())
    modules=normal['modules']
    changed={'Patchelf.CLI.Flags','Patchelf.Elf.MappedPathSet'}
    reverse=set(changed)
    while True:
        more={key for key,value in modules.items() if reverse.intersection(value['direct'])}
        if more.issubset(reverse):
            break
        reverse.update(more)
    assert len(reverse)==18
    counts=dict(modules=len(modules),physical=0,nonblank=0,projectImports=0)
    roster={}
    for name,old in sorted(modules.items()):
        local=str(Path(*name.split('.')))
        pinned=normal['Cli'] if name.startswith('Cli.') else candidate
        git_root=cli if name.startswith('Cli.') else repo
        project_path=local+'.lean' if name.startswith('Cli.') else 'lean/'+local+'.lean'
        text=subprocess.check_output(['git','-C',git_root,'show',pinned+':'+project_path])
        baseline=text
        if name in changed:
            baseline=subprocess.check_output(['git','-C',repo,'show',parent+':'+project_path])
        assert digest(baseline)==old['sourceSHA']
        counts['physical']+=len(text.splitlines())
        counts['nonblank']+=sum(bool(line.strip()) for line in text.splitlines())
        facets={}
        for ext,old_digest in old['facets'].items():
            leaf=local+ext
            assert digest((base/leaf).read_bytes())==old_digest
            facets[ext]=digest((upper/leaf).read_bytes())
            if name not in reverse:
                assert facets[ext]==old_digest
        imports=old['direct']
        if name in reverse:
            filename=local+'.lean'
            assert (source/filename).read_bytes()==text
            deps=subprocess.check_output([sdk/'lean','--deps',filename],cwd=source,env=dict(os.environ,LEAN_PATH=str(upper)),text=True).splitlines()
            direct=sorted('.'.join(Path(p).relative_to(upper).with_suffix('').parts) for p in deps if Path(p).is_relative_to(upper))
            assert direct==sorted(imports)
            roster[name]=dict(source=digest(text),imports=direct,facets=facets)
        counts['projectImports']+=len(imports)
    return dict(candidate=candidate,normalLedger=digest(normal_path.read_bytes()),sourceCounts=counts,recompiled=roster)
if __name__=='__main__':
    print(json.dumps(audit(*[Path(p).resolve() for p in sys.argv[1:]]),sort_keys=True,indent=2))
