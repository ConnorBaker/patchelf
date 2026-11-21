"""Verify the original untracked sources without writing to the historical project."""
import hashlib
import json
import os
import shutil
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from shlex import quote
repo=Path(__file__).resolve().parents[5]
old=repo/'semantics'
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'
cpp=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
bash=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with TemporaryDirectory() as tmp:
    d=Path(tmp); (d/'Elf').mkdir()
    files=[Path('Elf')/(n+'.lean') for n in ['Bytes','CString','Interpret','Load','Decode','Runpath']]+[Path('Main.lean')]
    hashes={str(f):sha(old/f) for f in files}
    env={**os.environ,'LEAN_PATH':str(d),'PATH':str(sdk)+':'+os.environ['PATH']}
    def run(*args,**kw):return subprocess.run(args,cwd=d,env=env,check=True,text=True,capture_output=True,**kw)
    for f in files:
        shutil.copyfile(old/f,d/f)
        run(sdk/'lean','-o',f.with_suffix('.olean'),f)
    run(sdk/'leanchecker','Main')
    driver=d/'runner'; driver.write_text('#!/bin/sh\ncd '+quote(str(d))+'\nexec '+quote(str(sdk/'lean'))+' --run Main.lean "$@"\n'); driver.chmod(0o755)
    env.update(ELF_SEMANTIC=str(driver),CPP_PATCHELF=str(cpp))
    suite=json.loads(run('python3',old/'tests/runpath.py').stdout)
    print('Original suite passed',file=__import__('sys').stderr)
    (d/'Check.lean').write_text('''import Main
open Elf
def display (b : ByteArray) : Except String String := do
  let o ← prepare b
  return s!"slot={o.slot.offset}/{o.slot.length} observed={o.observed.size}"
def main (args : List String) : IO Unit := do
  let [p,text] := args | throw (IO.userError "input and text")
  let b ← IO.FS.readBinFile p
  IO.println (repr (display b))
  match transform b text.toUTF8 with
  | .ok out => IO.println (repr (display out))
  | .error e => IO.println e
'''.replace('def main (args','def checkMain (args')+'\n#eval show IO Unit from pure ()\n')
    # The imported CLI already defines main. Evaluate only the extra declaration from a fresh input.
    flags=['-nostdlib','-shared','-fPIC','-Wl,--hash-style=both','-Wl,-soname,libowner.so','-Wl,-rpath,/longoriginal']
    run('cc',*flags,'-o','libowner.so','-xc','-',input='int check(void){return 7;}')
    b=bash.read_bytes(); assert sha(bash)=='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
    off=struct.unpack_from('<Q',b,32)[0]; size,n=struct.unpack_from('<HH',b,54)
    ps=[struct.unpack_from('<IIQQQQQQ',b,off+size*i) for i in range(n)]; dyn,=[p for p in ps if p[0]==2]
    rows=[(p,*struct.unpack_from('<QQ',b,p)) for p in range(dyn[2],dyn[2]+dyn[5],16)]
    i=next(i for i,r in enumerate(rows) if r[1]==0); assert rows[i+1][1]==0
    _,_,v=next(r for r in rows if r[1]==29); dup=bytearray(b);struct.pack_into('<QQ',dup,rows[i][0],29,v)
    (d/'dup').write_bytes(dup)
    probes={}
    base=(d/'Check.lean').read_text()
    for label,f in [('dso',d/'libowner.so'),('bash',bash),('duplicate',d/'dup')]:
        (d/'Probe.lean').write_text(base+'\n#eval checkMain ['+json.dumps(str(f))+',"."]\n')
        probes[label]=run(sdk/'lean','Probe.lean').stdout.splitlines()
    assert hashes=={str(f):sha(old/f) for f in files}
    print(json.dumps(dict(sdk=run(sdk/'lean','--version').stdout.strip(),sources=hashes,probes=probes,
        original_positive=list(suite['success']),rejection={k:v['stderr'] for k,v in suite['rejection'].items()}),indent=2))
