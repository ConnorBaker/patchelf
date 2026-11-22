"""Replay the actual two Lean constructors, ordinary output and AArch64 interpreter processes."""
import argparse
import gzip
import hashlib
import json
import os
import resource
import shutil
import struct
import subprocess as sp
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == 'research')
SCALAR = next(RESEARCH.glob('production-cli-parity/mips-runtime-debug/active-debug-add/adjacent/traversal/ScalarOnly.lean'))
SOURCE = Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1')
BASH = Path('/nix/store/brnhnyb8lq3sfkdsdq10i5w85b120imz-bash-interactive-5.3p20/bin/bash')
REQUEST = '$ORIGIN/../lib'
ENV = {'PATH': os.defpath, 'LC_ALL': 'C'}
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def fixtures(d, source):
    original = source.read_bytes()
    assert hashlib.sha256(original).hexdigest() == '564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1'
    (d/'stock').write_bytes(original)
    ph, sh = struct.unpack_from('<QQ', original, 32)
    # Repurpose the zero-file GNU_STACK record as an inert, distinct PT_LOAD.
    p = ph + 5*56
    for name, idx, shift, section, owner in [
        ('duplicate', 20, 22, 11, 5), ('unequal', 4, 22, 11, 5),
        ('unmoved', 4, 22, 11, 0), ('equal', 4, 21, 11, 5)]:
        b = bytearray(original)
        struct.pack_into('<II6Q', b, p, 1,4,0,0x60000,0,0,0,1)
        # Symbol st_info, st_shndx, st_value, and st_size share real program-record bytes.
        sym = p+shift
        b[sym+4] = 3
        struct.pack_into('<HQQ', b, sym+6, owner, 0x848, 0)
        sec = sh + idx*64
        struct.pack_into('<I', b, sec+4, section)
        struct.pack_into('<QQ', b, sec+24, sym, 24)
        struct.pack_into('<I', b, sec+44, 0)
        if idx == 20:
            struct.pack_into('<IIQQ', b, sec+40, 5,0,1,24)
        (d/name).write_bytes(b)
    assert sha(d/'unequal') == 'd0e63683fcf3ff968e68c090b94a8029514b24aa745481c205208d8abe12256e'
    return ['stock','duplicate','unequal','unmoved','equal']

def process_pair(d, interpreter, bash):
    image = d/'ld'
    shutil.copyfile(interpreter, image)
    image.chmod(0o755)
    program = d/'bash'
    if not program.exists():
        raw = bytearray(bash.read_bytes())
        ph = struct.unpack_from('<Q',raw,32)[0]
        stride, count = struct.unpack_from('<HH',raw,54)
        rows = [struct.unpack_from('<II6Q',raw,ph+i*stride) for i in range(count)]
        hit, = [r for r in rows if r[0] == 3]
        name = os.fsencode(image)+b'\0'
        assert len(name) <= hit[5]
        assert raw[hit[2]:hit[2]+hit[5]].split(b'\0')[0] == os.fsencode(SOURCE)
        raw[hit[2]:hit[2]+hit[5]] = name.ljust(hit[5],b'\0')
        program.write_bytes(raw)
        program.chmod(0o755)
    tail = [program,'-c','exit 43']
    return [sp.run(cmd,capture_output=True,env=ENV,timeout=12).returncode for cmd in [[image,*tail],tail]]

def checked(argv,*,env,cwd):
    return sp.run(argv,cwd=cwd,env=env,text=True,capture_output=True,check=True,timeout=45).stdout

def bindings(sdk, upper, lower, lean, roots):
    result={}
    def visit(name):
        if name in result: return
        partial=Path(*name.split('.')).with_suffix('.lean')
        source=next(q/partial for q in [upper,lower] if (q/partial).is_file())
        edges=[]
        for f in map(Path,lean('--deps',source).splitlines()):
            origin=next((p for p in [upper,lower] if f.is_relative_to(p)),None)
            if origin is None:
                assert f.is_relative_to(sdk.parent/'lib/lean'),f
            else: edges.append('.'.join(f.relative_to(origin).with_suffix('').parts))
        result[name]={'source':sha(source),'lines':len(source.read_bytes().splitlines()),'edges':edges,
            'facets':{e:sha(source.with_suffix(e)) for e in ['.olean','.olean.private','.olean.server','.ir']
                      if source.with_suffix(e).is_file()}}
        for child in edges: visit(child)
    def cost(names):
        seen=set()
        def go(n):
            if n in seen: return
            seen.add(n)
            for child in result[n]['edges']: go(child)
        for n in names: go(n)
        return [len(seen),sum(result[n]['lines'] for n in seen),sum(len(set(result[n]['edges'])) for n in seen)]
    for root in roots: visit(root)
    groups=[*[[k] for k in roots],roots]
    return {'modules':result,'costs':{','.join(group):cost(group) for group in groups}}

def exercise(args):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    sdk=args.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix='elf-load-') as tmp:
        d=Path(tmp)
        names=fixtures(d,args.source)
        checks={'sourceBash':{n:process_pair(d,d/n,args.bash) for n in names},'stages':{}}
        upper=d/'proof'
        upper.mkdir()
        for name in ['Cases.lean','Geometry.lean']: shutil.copy(HERE/name,upper/name)
        shutil.copy(SCALAR,upper/SCALAR.name)
        for version,lower in [('before',args.before.resolve()),('revised',args.revised.resolve())]:
            env=dict(ENV, PATH=str(sdk)+os.pathsep+os.defpath, LEAN_PATH=str(upper)+os.pathsep+str(lower))
            def lean(*cmd):
                return checked([sdk/'lean','-DwarningAsError=true',*cmd],cwd=upper,env=env)
            if version=='revised':
                for mod in ['ScalarOnly','Geometry']:
                    lean('-o',mod+'.olean',mod+'.lean')
                checked([sdk/'leanchecker','Geometry'],cwd=upper,env=env)
                (upper/'Audit.lean').write_text('import Geometry\n#print axioms BootstrapPrefix.writeLoad_pages\n#print axioms BootstrapPrefix.prefix_congruence\n')
                audit=lean('Audit.lean')
                assert 'sorryAx' not in audit and 'propext' in audit
                audit_source=next(RESEARCH.glob('denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/original-load-tail/installed-unload/prewrite/Audit.lean')).read_text()
                audit_source=audit_source.replace('import Forecast','import Geometry').replace('`Forecast,`LoadTail,`Point','`Geometry,`ScalarOnly')
                (upper/'Review.lean').write_text(audit_source)
                complete=lean('Review.lean')
                checks['kernel']={'allOwned':complete, **{'Geometry':sha(upper/'Geometry.olean'),'ScalarOnly':sha(upper/'ScalarOnly.olean'),'axioms':audit}}
            graph=bindings(sdk,upper,lower,lean,['Patchelf.Main']+(['Geometry'] if version=='revised' else []))
            runs={}
            for name,watch in [*((n,'-') for n in names),('stock','256560'),('stock','256561')]:
                key=name if watch=='-' else name+'-'+watch
                raw=d/('raw-'+version+key)
                report=lean('--run','Cases.lean',d/name,raw,watch).splitlines()
                rec={'source':sha(d/name),'raw':sha(raw) if raw.exists() else None,'read':report}
                if raw.exists():
                    rec['rawBash']=process_pair(d,raw,args.bash)
                if watch=='-':
                    dst=d/('cli-'+version+key)
                    sentinel=b'untouched destination\n'
                    dst.write_bytes(sentinel)
                    dst.chmod(0o640)
                    run=sp.run([sdk/'lean','--run',HERE.parent/'Run.lean','--add-rpath',REQUEST,
                                '--output',dst,d/name],env=env,cwd=upper,capture_output=True,text=True,timeout=45)
                    rec.update(cliStatus=run.returncode, cliError=run.stderr.replace(str(d),'TMP').strip(),
                               cliOutput=sha(dst), cliMode=oct(dst.stat().st_mode & 0o777))
                    if run.returncode:
                        assert dst.read_bytes()==sentinel and rec['cliMode']=='0o640'
                    else:
                        assert raw.exists() and sha(raw)==sha(dst)
                        rec['publishedBash']=process_pair(d,dst,args.bash)
                runs[key]=rec
            checks['stages'][version]={'source':sha(lower/'Patchelf/Elf/BootstrapPrefix.lean'),'cases':runs, **graph,
                  'main':sha(lower/'Patchelf/Main.olean'),'flags':sha(lower/'Patchelf/CLI/Flags.olean')}
        return checks

if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ['sdk','before','revised']: ap.add_argument(arg,type=Path)
    ap.add_argument('--source',type=Path,default=SOURCE)
    ap.add_argument('--bash',type=Path,default=BASH)
    ap.add_argument('--report',type=Path)
    a=ap.parse_args()
    report=exercise(a)
    if a.report: a.report.write_text(json.dumps(report,indent=2)+'\n')
    else:
        assert report==json.loads(gzip.decompress((HERE/'observed.json.gz').read_bytes()))
        print('All original, constructor, validator, ordinary command and process controls matched.')
