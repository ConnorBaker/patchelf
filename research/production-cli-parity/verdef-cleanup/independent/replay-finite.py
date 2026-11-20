"""Compile the research proof on a caller-provided complete production build, then replay two GNU/Linux DSOs."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', required=True, type=Path)
parser.add_argument('--project', required=True, type=Path, help='source-consistent built production lean directory')
parser.add_argument('--binary', required=True, type=Path)
parser.add_argument('--result', required=True, type=Path, help='new evidence directory')
parser.add_argument('--cc', default='cc')
args = parser.parse_args()
src = Path(__file__).resolve().parent
out = args.result.resolve()
out.mkdir(parents=True, exist_ok=False)
lib = args.project.resolve() / '.lake'
lean = args.lean.resolve()
binary = args.binary.resolve()
record = json.loads((src/'sources.json').read_text())
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(str(p) for p in (out, src/'imports', lib/'build/lib/lean', lib/'packages/Cli/.lake/build/lib/lean'))
digest = lambda bs: hashlib.sha256(bs).hexdigest()

def run(cmd, log, *, research=False):
    with (out/log).open('wb') as stream:
        subprocess.run(cmd, cwd=out, env=env if research else None, stdout=stream, stderr=subprocess.STDOUT, check=True)

sdk = subprocess.check_output([lean,'--version'], text=True).strip()
if re.search(r'\bversion 4\.29\.1\b', sdk) is None:
    raise SystemExit('expected Lean 4.29.1')
# Independent build is already completed in this SAME fresh research closure.
for item in record['modules']:
    name=item['module']
    data=(src/'sources'/f'{name}.lean').read_bytes()
    if digest(data)!=item['sha256']:
        raise SystemExit(f'source differs: {name}')
    (out/f'{name}.lean').write_bytes(data)
(out/'Audit.log').write_bytes((src/'Audit.log').read_bytes())

audit = (out/'Audit.log').read_text()
observed = sorted({n.strip() for g in re.findall(r'depends on axioms: \[(.*?)\]',audit) for n in g.split(',')})
owned = {k:len(re.findall(rf'^OWNED {k} ',audit,re.M)) for k in record['audited_modules']}
if not all(owned.values()) or set(observed)-{'propext','Quot.sound','Classical.choice'}:
    raise SystemExit('incomplete declaration audit or additional axioms')

old = '/nix/store/'+'0'*32+'-versioned-runpath/lib'
(out/'fixture.c').write_text('int example(void) { return 42; }\n')
fixtures = []
for name, version in [('defined','LIBEXAMPLE_1.0'),('natural-alias','lib')]:
    (out/'versions.map').write_text(f'{version} {{ global: example; local: *; }};\n')
    source = out/f'{name}.so'
    cmd = [args.cc,'-shared','-fPIC','-nostdlib','-Wl,-soname,example.so','-Wl,--version-script=versions.map',
           f'-Wl,-rpath,{old}','fixture.c','-o',source.name]
    run(cmd, f'{name}-cc.log')
    before = source.read_bytes()
    if before[:6] != b'\x7fELF\x02\x01':
        raise SystemExit('fixture compiler must produce ELF64-LE')
    dst = out/f'{name}-edited.so'
    request = [str(binary),'--set-rpath','/new','--output',dst.name,source.name]
    run(request,f'{name}-edit.log')
    run([binary,'--print-rpath',dst.name],f'{name}-path.log')
    if (out/f'{name}-path.log').read_bytes() != b'/new\n' or source.read_bytes() != before:
        raise SystemExit(f'{name}: input changed or public request differs')
    libfile = ctypes.CDLL(str(dst))
    lookup = ctypes.CDLL(None).dlvsym
    lookup.argtypes = [ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
    lookup.restype = ctypes.c_void_p
    fn = lookup(libfile._handle,b'example',version.encode())
    if not fn or ctypes.CFUNCTYPE(ctypes.c_int)(fn)() != 42:
        raise SystemExit(f'{name}: native versioned export changed')
    after = dst.read_bytes()
    if name=='defined' and (old.encode() in after or b'0'*32 in after):
        raise SystemExit('fixture retained an obsolete store reference')
    fixtures.append({'variant':name,'cc':cmd,'source_sha256':digest(before),'output_sha256':digest(after),
                     'request':request[1:],'version':version,'dlvsym_result':42,'obsolete_full_path_count':after.count(old.encode())})
run([lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','--run',record['witness']+'.lean',
     'defined.so','natural-alias.so'],'witness.log',research=True)
witness_lines = (out/'witness.log').read_text().splitlines()
for name, state in [('defined','true'),('natural-alias','false')]:
    if not any(line.startswith(name+'.so: ') and f'namesAway={state},' in line and
               f'certified={state},' in line for line in witness_lines):
        raise SystemExit(f'{name}: missing source certificate discriminator')
result = dict(toolchain=sdk, binary_sha256=digest(binary.read_bytes()), declared_modules=len(record['modules']),
              audit=owned, axioms=observed, native=fixtures, witness=(out/'witness.log').read_text())
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print((out/'result.json').read_text())
