"""Run on GNU AArch64 with the selected editor binary and Lean 4.29.1."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json
import os
import re
import subprocess
import sys

from geometry import storage

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ARCH = 'alpha ia64 mips mipsel pie-powerpc powerpc sh4 sparc'.split()
SELECTED = 'e9b1ef4869f5b51cb1dd9d8e89725c28ed498fa6'
UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
INTERP = '/lib/ld-linux-aarch64.so.1'
RPATH = '/foo:/bar:/xxxxxxxxxxxxxxx'
hash_bytes = lambda b: sha256(b).hexdigest()


def git(rev, name):
    return subprocess.check_output(['git','-C',REPO,'show',f'{rev}:{name}'])


def run(native, lean, installed):
    assert hash_bytes(native.read_bytes()) == 'e6aa9b24a1b21d396cf3498bc4b7b0c8843bcb9d383b90574c1b74e01fcae0d5'
    with TemporaryDirectory() as temp:
        d = Path(temp)
        env = dict(os.environ, LC_ALL='C', LEAN_PATH=str(d))
        def call(args, check=True):
            return subprocess.run(args,cwd=d,env=env,capture_output=True,check=check)
        for name in ARCH:
            (d/name).write_bytes(git(UPSTREAM, 'tests/no-rpath-prebuild/no-rpath-'+name))
        (d/'Editor').mkdir()
        for mod in ['Header','StringPool','Section','Versions','ResolutionView']:
            path = Path('Editor',mod+'.lean')
            (d/path).write_bytes(git(SELECTED,'editor/'+str(path)))
            call([lean,'-DwarningAsError=true','-o',path.with_suffix('.olean'),path])
        (d/'Trace.lean').write_bytes(git(SELECTED,'editor/Editor/Dynamic.lean')+b'\n'+
                                     (HERE/'Trace.lean.inc').read_bytes())
        trace = call([lean,'--run','Trace.lean',*ARCH]).stdout.decode().splitlines()
        report = {}
        for row in trace:
            name,objects,image,reloc,operands,pages = row.split('\t')
            assert objects==image=='ok' and operands=='unsupported ELF relocation ABI'
            src = (d/name).read_bytes()
            opt = [] if name=='pie-powerpc' else ['--page-size','4096']
            assert call([native,*opt,'--print-rpath',name]).stdout == b'\n'
            edited = call([native,*opt,'--set-interpreter',INTERP,'--set-rpath',RPATH,name],False)
            assert edited.returncode==1 and not edited.stdout and (d/name).read_bytes()==src
            assert edited.stderr==b'patchelf: uninspected interpreter memory readers\n'
            results = {}
            for label,args in [('interp',['--set-interpreter',INTERP]),('rpath',['--set-rpath',RPATH]),
                               ('both',['--set-interpreter',INTERP,'--set-rpath',RPATH])]:
                (d/'out').write_bytes(b'prior')
                result = call([native,*opt,*args,'--output','out',name],False)
                assert result.returncode==1 and not result.stdout and (d/'out').read_bytes()==b'prior'
                results[label] = result.stderr.decode().strip()
            listing = call(['readelf','-rDW',name]).stdout.decode()
            # A JMPREL record can also be contained in DT_RELA. Count distinct displayed rows.
            rows = {x.strip() for x in listing.splitlines() if re.search(r'\bR_\w+',x)}
            kinds = sorted(re.search(r'\bR_\w+',x)[0] for x in rows)
            report[name] = dict(sha256=hash_bytes(src), geometry=storage(src),objects=objects,image=image,
                                relocations=reloc,operands=operands,pages=pages,commands=results,
                                relocation_kinds={k:kinds.count(k) for k in sorted(set(kinds))})
        probe = {}
        for index in [5,6]:
            lib=d/f'lib{index}.so'
            out=d/f'changed{index}'
            (d/'app.c').write_bytes((HERE/'app.c').read_bytes())
            call(['cc','-shared','-fPIC','-nostdlib','-Wl,--build-id=none,--hash-style=gnu',
                  f'-DINDEX={index}','app.c','-o',lib.name])
            call([native,'--set-interpreter','/pkg-B/ld.so','--output',out,lib])
            def live(p): return int(call([sys.executable,'-c','from ctypes import CDLL; import sys; print(CDLL(sys.argv[1]).package_byte())',p]).stdout)
            a,b = lib.read_bytes(),out.read_bytes()
            def position(raw):
                order='little'
                so=int.from_bytes(raw[32:40],order)
                pn=int.from_bytes(raw[56:58],order)
                for j in range(so,so+pn*56,56):
                    if int.from_bytes(raw[j:j+4],order)==3: return int.from_bytes(raw[j+8:j+16],order)
                raise ValueError('missing interpreter')
            assert live(lib)==live(out)==b'/pkg-A/ld.so'[index]
            assert call([native,'--print-interpreter',out]).stdout==b'/pkg-B/ld.so\n'
            delta=sum(x!=y for x,y in zip(a,b))+abs(len(b)-len(a))
            assert (delta==1)==(index==6) and (position(a)==position(b))==(index==6)
            probe[index]=dict(source=hash_bytes(a),output=hash_bytes(b),before=position(a),after=position(b),
                              changed_bytes=delta,live=live(out))
        if installed:
            src=installed.read_bytes()
            orig=call([native,'--print-interpreter',installed]).stdout.decode().strip()
            with TemporaryDirectory(prefix='fi.',dir='/tmp') as aliasdir:
                target=Path(aliasdir)/('x'*(len(orig)-len(aliasdir)-1))
                target.symlink_to(orig)
                out=d/'package'
                call([native,'--set-interpreter',target,'--output',out,installed])
                argv=['--noprofile','--norc','-c','printf "%s\\n" "$BASH_VERSION"']
                assert call([installed,*argv]).stdout==call([out,*argv]).stdout
                assert call([native,'--print-interpreter',out]).stdout.strip()==os.fsencode(target)
                old=orig.encode()+b'\0'
                assert src.count(old)==1 and out.read_bytes()==src.replace(old,os.fsencode(target)+b'\0')
                probe['installed']=dict(source_sha256=hash_bytes(src),version=call([out,*argv]).stdout.decode().strip(),
                                        size=len(src),interpreter_bytes=len(old),original_loader=orig)
        return dict(sources=report, package=probe)


if __name__=='__main__':
    binary, sdk, *rest = sys.argv[1:]
    print(json.dumps(run(Path(binary).resolve(),Path(sdk).resolve(),Path(rest[0]).resolve() if rest else None),
                     indent=2))
