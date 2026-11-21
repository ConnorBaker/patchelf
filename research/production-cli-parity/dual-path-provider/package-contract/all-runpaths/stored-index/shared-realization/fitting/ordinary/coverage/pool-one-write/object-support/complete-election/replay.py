"""Recompile the joined source certificate from a source- and facet-matched flat parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
support = here.parent
receipts = json.loads((here/'receipts.json').read_text())
parent = json.loads(gzip.decompress((support/'bindings.json.gz').read_bytes()))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('sdk_bin',type=Path)
parser.add_argument('flat_parent',type=Path)
parser.add_argument('--cases',nargs='*',choices=list(receipts['outcomes']),default=list(receipts['outcomes']))
args = parser.parse_args()
sdk, lower = args.sdk_bin.resolve(), args.flat_parent.resolve()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for mod, entry in parent.items():
    base = lower.joinpath(*mod.split('.'))
    for ext, fingerprint in {'.lean':entry['sourceSHA'],**entry['facets']}.items():
        assert sha(base.with_suffix(ext)) == fingerprint, (mod,ext)
repository = Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
with tempfile.TemporaryDirectory(prefix='complete-object-election-') as temp:
    work = Path(temp)
    env = os.environ | {'PATH':str(sdk)+os.pathsep+os.environ['PATH'],
                        'LEAN_PATH':os.pathsep.join(map(str,(work,lower)))}
    def run(*cmd, capture=False):
        return subprocess.run(cmd,cwd=work,env=env,check=True,capture_output=capture,text=True)
    for mod, entry in receipts['compiled'].items():
        f = work/(mod+'.lean')
        if mod=='NameCore':
            f.write_bytes(subprocess.check_output(['git','-C',repository,'cat-file','blob',
                                                   '024f7084541c462fd61d0252bd7b1b27f57e87ce']))
        else:
            group = support/'declared-roster' if mod in ['DeclaredGeometry','DeclaredRoster','SourceRoleView'] else (
                    support/'mapped-counts' if mod in ['Acquire','SparseFile','FreshSource'] else here)
            f.write_bytes((group/f.name).read_bytes())
        assert sha(f)==entry['sourceSHA'],mod
        deps=run(sdk/'lean','--deps',f.name,capture=True).stdout.splitlines()
        direct=[]
        for dep in map(Path,deps):
            if dep.is_relative_to(sdk.parent):
                continue
            base=work if dep.is_relative_to(work) else lower
            direct.append('.'.join(dep.relative_to(base).with_suffix('').parts))
        assert sorted(direct)==entry['direct'],(mod,direct)
        run(sdk/'lean','-DwarningAsError=true','-o',mod+'.olean',f.name)
        assert sha(f.with_suffix('.olean'))==entry['facets']['.olean'],mod
    run(sdk/'leanchecker','FromOriginalObjects')
    for f in ['z','zstd','ordered']:
        (work/f).write_bytes(gzip.decompress((support.parent/'native-69805713e/fixtures'/(f+'.gz')).read_bytes()))
    run(sys.executable,support.parent/'mapped-rows/alternate.py','ordered','ordered-equal','ordered-changed')
    for case in args.cases:
        expected=receipts['outcomes'][case]
        assert sha(work/case)==expected['source_sha256']
        result=run(sdk/'lean','--run','Cases.lean',case,capture=True).stdout.strip()
        assert result==expected['result'],(case,result)
        print(result,flush=True)
