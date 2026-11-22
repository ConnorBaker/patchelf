"""Reproduce the public interpreted commands on GNU/Linux AArch64, Lean 4.29.1."""
import argparse, graphlib, gzip, hashlib, json, os, re, shutil, subprocess as sp, sys, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
for key in ['repo','sdk','selected','upstream']: ap.add_argument(key,type=Path)
ap.add_argument('--warm',type=Path,help='directory containing the bound product sources and facets')
a=ap.parse_args()
repo=a.repo.resolve(); sdk=a.sdk.resolve(); load=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
vendor=repo/'research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor'
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda key:sp.check_output(['git','-C',repo,'show',load['product']+':'+key])
with tempfile.TemporaryDirectory(prefix='checked-add-set-') as tmp:
    work=Path(tmp); lib=work/'lean';lib.mkdir()
    env={**os.environ,'PATH':str(sdk/'bin')+':'+os.environ['PATH'],'LEAN_PATH':str(lib),'PYTHONDONTWRITEBYTECODE':'1'}
    def run(cmd,**kwargs):return sp.run(cmd,cwd=lib,env=env,check=True,**kwargs)
    (work/'version').write_bytes(git('version'))
    for m in graphlib.TopologicalSorter({m:v['direct'] for m,v in load['roster'].items()}).static_order():
        v=load['roster'][m]; stem=Path(m.replace('.','/')); src=stem.with_suffix('.lean'); file=lib/src
        file.parent.mkdir(parents=True,exist_ok=True)
        data=git('lean/'+str(src)) if m.startswith('Patchelf.') else gzip.decompress((vendor/(m+'.lean.gz')).read_bytes())
        assert sha(data)==v['source'],m
        file.write_bytes(data)
        if a.warm:
            for ext,h in v['facets'].items():
                old=a.warm/stem.with_suffix(ext);assert sha(old.read_bytes())==h,m
                shutil.copyfile(old,lib/stem.with_suffix(ext))
        else:run(['lean','-DwarningAsError=true','-o',stem.with_suffix('.olean'),src])
    shutil.copyfile(here/'AddRequest.lean',lib/'AddRequest.lean')
    run(['lean','-DwarningAsError=true','-o','AddRequest.olean','AddRequest.lean'])
    run(['leanchecker','AddRequest'])
    run(['lean','-c',work/'args.c','Patchelf/CLI/FlagArgs.lean'])
    boxed=re.search(r'(?ms)^LEAN_EXPORT lean_object\* l_Patchelf_CLI_readArgumentFile___boxed\([^;]*?\) \{.*?^\}\n\}',(work/'args.c').read_text())
    assert boxed
    wrapper=work/'wrapper.c';wrapper.write_bytes(git('lean/ffi/posix.c')+b'\n'+boxed[0].encode()+b'\n')
    bridge=work/'args.so';run(['cc','-shared','-fPIC','-I'+str(sdk/'include'),wrapper,'-o',bridge])
    selected=a.selected.resolve();up=a.upstream.resolve();assert sha(selected.read_bytes())=='9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981'
    assert sha(up.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    dest=work/'fixtures'
    got=run([sys.executable,'-B',here/'cases.py',repo,dest,sdk/'bin/lean',here/'Run.lean',selected,up,bridge],capture_output=True)
    assert json.loads(got.stdout)==json.load(gzip.open(here/'cases.json.gz'))
    run(['lean','--run',here/'IOProbe.lean',dest/'control',work/'stream-sentinel'])
    print('PASS source binding, kernel, ordinary commands, independent readers, guest and I/O controls')
