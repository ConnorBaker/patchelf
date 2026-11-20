"""Compare the interpreted ordinary Lean dispatcher with the linked production CLI."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['native-dir','sdk','sources','out','debug','lean-main']:
    p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
lean=a.native_dir/'repo/lean'
lib=lean/'.lake/build/lib/lean'
cli=lean/'.lake/packages/Cli/.lake/build/lib/lean'
env={**os.environ,'LEAN_PATH':str(lib)+':'+str(cli)}
version_map=a.out/'ffi.map'
version_map.write_text('{ global: lp_patchelf_Patchelf_CLI_readArgumentFile___boxed; local: *; };\n')
objects=[lean/'.lake/build/ir/Patchelf/CLI/FlagArgs.c.o.export',lean/'.lake/build/c/posix.o']
ffi=a.out/'ffi.so'
subprocess.run(['cc','-shared',f'-Wl,--gc-sections,-z,lazy,--version-script={version_map}',*objects,'-o',ffi],check=True)
editors={'source':[a.sdk,'--load-dynlib='+str(ffi),'--run',a.lean_main],'linked':[a.native_dir/('native-ready' if (a.native_dir/'native-ready').is_file() else 'frozen')]}
matrix={}
for name,src,flags in [('debug',a.debug,['--remove-rpath']),('same',a.sources/'p0m1.so',['--set-rpath']),('head-force',a.sources/'p0m0.so',['--force-rpath','--set-rpath']),('mid-mixed',a.sources/'p1m1.so',['--set-os-abi','linux','--set-rpath'])]:
    if name!='debug':
        payload={'same':b'/independent/sufficiently/long/lookup/path\0suffix','head-force':b'\0tail\xfe','mid-mixed':b'/p\0tail\xff'}[name]
        req=a.out/(name+'.raw');req.write_bytes(payload);flags+=[f'@{req}']
    cases={}
    for role,argv in editors.items():
        target=a.out/(role+'-'+name+'.so');target.write_bytes(b'old destination')
        q=subprocess.run([*argv,*flags,'--output',target,src],capture_output=True,env=env,timeout=60)
        cases[role]={'rc':q.returncode,'stdout':q.stdout.hex(),'stderr':q.stderr.hex(),'target':sha(target)}
    matrix[name]=dict(cases=cases,agree=cases['source']==cases['linked'],source=sha(src))
report=dict(ffi=sha(ffi),ffi_inputs={str(x):sha(x) for x in objects},runner=sha(a.lean_main),oleans={str(x):sha(x) for x in [lib/'Patchelf/CLI/Flags.olean',lib/'Patchelf/Elf/MappedPathSet.olean']},sdk=sha(a.sdk),matrix=matrix)
(a.out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
