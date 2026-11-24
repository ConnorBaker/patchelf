"""Compare SET+BUILD on a running package and a file with only a named DYNAMIC."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


def compare(d, original_fixture, editors, require_static_success=False):
    parent = Path(__file__).resolve().parents[2]
    c = runpy.run_path(str(parent/'check.py'))
    name = c['LIB']
    first, other = d/'first', d/'other'
    for loc, value in ((first,17),(other,29)):
        loc.mkdir()
        c['link'](loc/name,f'int value(void){{return {value};}}','-Wl,--build-id=none','-Wl,-soname,'+name)
    lib = d/'client.so'
    c['link'](lib,'extern int value(void); int package_status(void){return value();}',
              '-Wl,--build-id=none','-Wl,-rpath,'+str(first),'-L'+str(first),'-lstable')
    probe = d/'observe'
    subprocess.run(['cc',parent.parent/'observe.c','-ldl','-o',probe],check=True)
    assert not any(ph[0]==4 for _,ph in c['rows'](lib.read_bytes()))
    assert c['view'](probe,lib)[:2]==(None,17)
    results = {}
    for tool in editors:
        rows=results[tool.name]={}
        for case, source in [('runtime',lib),('named',original_fixture)]:
            out=d/'out'
            out.write_bytes(b'unpublished')
            out.chmod(0o640)
            args=['--print-rpath','--set-rpath',str(other),'--build-resolution-cache','--output',out,source]
            r=subprocess.run([tool,*args],capture_output=True)
            row=rows[case]=dict(rc=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),mode=oct(out.stat().st_mode&0o777),
                                file=hashlib.sha256(out.read_bytes()).hexdigest())
            if r.returncode:
                assert out.read_bytes()==b'unpublished'
            else:
                assert subprocess.check_output([tool,'--print-rpath',out]).strip()==bytes(other)
                if case=='named':
                    assert subprocess.check_output([editors[0],'--print-rpath',out])==bytes(other)+b'\n'
                    assert not any(ph[0]==4 for _,ph in c['rows'](out.read_bytes()))
                    assert all(title != b'.note.nixos.ldcache' for title, _ in c['named'](out.read_bytes()))
                if case=='runtime':
                    desc,value,_=c['view'](probe,out)
                    assert (desc,value)==(name.encode()+b'\0='+bytes(other/name)+b'\0\0',29)
                    row.update(provider=value, descriptor=desc.hex())
            assert row['mode']=='0o640'
            if require_static_success and case=='named' and tool in (editors[0],editors[-1]):
                assert not r.returncode
                expected=out.read_bytes()
                out.write_bytes(b'unpublished')
                with open('/dev/full','wb') as sink:
                    full=subprocess.run([tool,*args],stdout=subprocess.PIPE,stderr=sink)
                row['full_stderr']={'rc':full.returncode,'stdout':full.stdout.decode(),
                                    'file':hashlib.sha256(out.read_bytes()).hexdigest()}
                assert full.returncode==0 and full.stdout==r.stdout
                assert out.read_bytes()==expected and out.stat().st_mode&0o777==0o640
    assert results[editors[-1].name]['runtime']['provider']==29
    return results


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--require-static-success',action='store_true')
    parser.add_argument('fixture',type=Path)
    parser.add_argument('editors',type=Path,nargs='+')
    args=parser.parse_args()
    fixture=args.fixture.resolve()
    editors=[p.resolve() for p in args.editors]
    with tempfile.TemporaryDirectory() as tmp:
        rows=compare(Path(tmp),fixture,editors,args.require_static_success)
        if args.require_static_success:
            reference=rows[editors[0].name]['named']
            selected=rows[editors[-1].name]['named']
            assert selected['rc']==0 and selected['stdout']==reference['stdout']=='\n'
            assert selected['stderr']==reference['stderr']=='warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written\n'
        print(json.dumps(rows,indent=2))
