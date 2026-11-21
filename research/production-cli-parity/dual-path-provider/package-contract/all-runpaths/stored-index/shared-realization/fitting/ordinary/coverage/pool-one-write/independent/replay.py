"""Re-run from an existing Lean bin, candidate upper, original lower, and f2c editor."""
from pathlib import Path
import hashlib
import json
import os
import runpy
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
pool = here.parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
sdk, upper, lower, native = map(lambda p: Path(p).resolve(), sys.argv[1:])
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (upper, lower))))
digest = lambda b: hashlib.sha256(b).hexdigest()
original = lambda p: subprocess.check_output(['git','-C',repo,'show','f2c1d1e99:lean/'+p])
assert digest((upper/'Single.lean').read_bytes()) == 'dc8b77d523a89a3cd624f7b2b2d7b34fcf2b9ccc2c44c097fcd852555a40f1a5'
with native.open('rb') as f:
    assert hashlib.file_digest(f,'sha256').hexdigest() == 'e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec'

def lean(src, *args):
    return subprocess.check_output([sdk/'lean', '--run', src, *args], env=env, text=True)

def page_result(b):
    base, = struct.unpack_from('<Q', b, 32)
    size, count = struct.unpack_from('<HH', b, 54)
    ph = [struct.unpack_from('<IIQQQQQQ', b, base+i*size) for i in range(count)]
    va, = [h[3] for h in ph if h[0]==2]
    loads = [h for h in ph if h[0]==1]
    origins = [h[2]//4096*4096+va-h[3]//4096*4096 for h in loads
               if h[3]//4096 <= va//4096 < (h[3]+h[5]+4095)//4096]
    return {'LOAD_vaddrs':[h[3] for h in loads], 'file_offsets':origins,
            'elected_tag':struct.unpack_from('<Q',b,origins[-1])[0]}

def run(work):
    base = dict(runpy.run_path(str(pool/'check.py'))['cases']())
    variants = runpy.run_path(str(pool/'lean/watch.py'))
    z, dup = base['z'], base['dup-last']
    fixtures = {'watch0':variants['watch'](dup,0), 'watch7':variants['watch'](dup,7),
                'shadow':variants['shadow'](z), 'ordered':variants['ordered_shadow'](z)}
    imports = []
    for mod in sorted((lower/'Patchelf').rglob('*.lean')):
        rel = mod.relative_to(lower)
        assert mod.read_bytes() == original(str(rel))
        imports.append('import all '+'.'.join(rel.with_suffix('').parts))
    assert len(imports)==54
    val = original('Patchelf/Elf/Validate.lean').decode().replace(
        'public import Patchelf.Elf.Parser', 'public import Patchelf.Elf.Parser\n'+'\n'.join(imports))
    validator = work/'Val.lean'
    validator.write_text(val+"""
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    IO.println (repr (Patchelf.Elf.validateBytes b))
""")
    operand = work/'operand'
    operand.write_bytes(b'$ORIGIN/../lib\x00tag')
    results = {}
    to_validate = []
    for name, data in fixtures.items():
        src = work/name
        src.write_bytes(data)
        log = lean(here/'Probe.lean',src,src)
        raw_files = sorted(work.glob(name+'.*.raw'))
        to_validate.extend([src,*raw_files])
        row = {'input_sha256':digest(data),'checks':[l.split('\t') for l in log.splitlines()],
               'raw_sha256':{f.name:digest(f.read_bytes()) for f in raw_files},'native':{}}
        if name.startswith('watch'):
            pos=130480+int(name[-1])
            row['object']={f.name:f.read_bytes()[pos] for f in [src,*raw_files]}
        else:
            row['mapped']={f.name:page_result(f.read_bytes()) for f in [src,*raw_files]}
        for mode,arg in [('literal','$ORIGIN/../lib'),('counted','@'+str(operand))]:
            dest = work/'destination'
            dest.write_bytes(b'sentinel')
            p=subprocess.run([native,'--force-rpath','--set-rpath',arg,'--output',dest,src],capture_output=True)
            result=dest.read_bytes()
            row['native'][mode]=[p.returncode,p.stderr.decode().strip(),digest(result),
                                 result==b'sentinel',result.count(operand.read_bytes()+b'\x00')]
        results[name]=row
    valid=lean(validator,*to_validate).splitlines()
    assert len(valid)==len(to_validate) and all(x=='Except.ok ()' for x in valid)
    return {'f2c_validateBytes_ok':[f.name for f in to_validate], 'cases':results}

with tempfile.TemporaryDirectory() as temp:
    print(json.dumps(run(Path(temp)),sort_keys=True,indent=2))
