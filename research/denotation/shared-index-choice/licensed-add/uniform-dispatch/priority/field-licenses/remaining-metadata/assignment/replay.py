"""Verify the complete parent and recompile the three affected normal modules and two proof leaves."""
import argparse
import concurrent.futures
import gzip
import json
import os
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
field=here.parents[1]
priority=field.parent
shared=runpy.run_path(str(field/'replay.py'))
read,verify,module,git_source=(shared[k] for k in ('read','verify','module','git_source'))
bindings=json.loads((here/'bindings.json').read_bytes())
parent=bindings['parent']
leaves=list(bindings['modules'])

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ['sdk','product2038','original','provider']:
        ap.add_argument(key,type=lambda s:Path(s).resolve())
    a=ap.parse_args()
    r=read(priority/'bindings.json.gz')
    graph=(read(priority.parent.parent/'bindings.json.gz')['graph'] |
           read(priority.parent/'reverse.json.gz')['reverse'] |
           read(priority.parent/'prefix-bindings.json.gz')['trial'] |
           r['priority']['changes'] | r['stops']['changes'])
    old=json.loads((field/'reverse.json').read_bytes())
    reach=set()
    def visit(n):
        if n not in reach:
            reach.add(n)
            for d in graph[n]['direct']:visit(d)
    visit('Patchelf.Main')
    assert len(reach)==146
    with tempfile.TemporaryDirectory(prefix='elf-assignment-') as root:
        d=Path(root);w=d/'product';proof=d/'proof';proof.mkdir()
        for name in sorted(reach):
            row=graph[name]
            for ext,h in old.get(name,{'.lean':row['source'],**row['facets']}).items():
                f=module(name).with_suffix(ext)
                verify(a.product2038/f,h)
                if name in leaves and ext!='.lean':continue
                (w/f).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(a.product2038/f,w/f)
        (d/'version').write_bytes(git_source(f'{parent}:version'))
        sp.run(['patch','-s','-p2','-i',here/'product.patch'],cwd=w,check=True)
        only,=(shared['repo']/'research').rglob('scheduled-emission/AnySuccess.lean')
        shutil.copyfile(only,proof/'AnySuccess.lean')
        shutil.copyfile(here/'Whole.lean',proof/'Whole.lean')
        env=dict(os.environ,LEAN_PATH=f'{proof}:{w}',PATH=f'{a.sdk}:{os.environ["PATH"]}')
        for n in leaves:
            loc=w if n in reach else proof
            f=module(n)
            sp.run([a.sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f.with_suffix('.lean')],cwd=loc,env=env,check=True)
            for ext,h in bindings['modules'][n].items():verify(loc/f.with_suffix(ext),h)
        def deps(n):
            out=sp.check_output([a.sdk/'lean','--deps',module(n).with_suffix('.lean')],cwd=w,env=env,text=True)
            ds=set('.'.join(p.relative_to(w).with_suffix('').parts) for line in out.splitlines() if (p:=Path(line)).is_relative_to(w))
            assert ds==set(graph[n]['direct']),n
            return len(ds)
        with concurrent.futures.ThreadPoolExecutor(4) as workers:
            assert sum(workers.map(deps,reach))==342
        assert sum(len((w/module(n).with_suffix('.lean')).read_bytes().splitlines()) for n in reach)==34774
        sp.run([a.sdk/'leanchecker','--fresh','Whole'],cwd=proof,env=env,check=True)
        prior=json.loads(sp.check_output([sys.executable,'-B',field/'cases.py',a.sdk,w,a.original,a.provider]))
        assert prior==json.loads((field/'results.json').read_bytes())
        run=runpy.run_path(str(here/'cases.py'))['test']
        expected=json.loads(gzip.decompress((here/'controls.json.gz').read_bytes()))
        (d/'run').mkdir()
        assert run(a.sdk/'lean',w,a.original,a.provider,d/'run')==expected['selected']
        marker=runpy.run_path(str(here/'slack_control.py'))['observe']
        (d/'mark').mkdir()
        assert marker(a.sdk/'lean',w,a.original,a.provider,d/'mark')==expected['marker']
        print('146 normal modules / 342 edges / 34,774 lines; 2 research leaves, fresh kernel; nine prior controls, fourteen successive GNU command outputs and dormant marker verified.')

if __name__=='__main__':main()
