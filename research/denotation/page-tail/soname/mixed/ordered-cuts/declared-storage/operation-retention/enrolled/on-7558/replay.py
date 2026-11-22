"""Check the frozen 7558 Flags source/facet prefix, kernels and two ordinary file actions."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
modules = ['Law', 'Member', 'Acquire', 'Phase', 'FileAll']
sha = lambda b: hashlib.sha256(b).hexdigest()

def run(sdk, lower):
    original = json.loads(gzip.decompress((here.parents[2] / 'normal-native-d11194a45/main.json.gz').read_bytes()))
    assert sha((sdk/'lean').read_bytes()) == original['sdk']['lean']
    changed = json.loads(gzip.decompress((here.parents[1]/'typed-add/bindings.json.gz').read_bytes()))['note-and-positions']['changed']
    ledger = {n:dict(source=r['sourceSHA'], facets=r['facets'], direct=r['direct']) for n,r in original['modules'].items()}
    ledger.update(changed)
    bound = set()
    def bind(name):
        if name in bound: return
        bound.add(name)
        r=ledger[name]; f=name.replace('.', '/')
        for ext,digest in {'.lean':r['source'], **r['facets']}.items():
            assert sha((lower/(f+ext)).read_bytes()) == digest, (name,ext)
        for dep in r['direct']: bind(dep)
    bind('Patchelf.CLI.Flags')
    assert len(bound)==146
    with tempfile.TemporaryDirectory(prefix='bare-add-7558-') as tmp:
        w=Path(tmp)
        env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(w)+':'+str(lower))
        def call(*argv): return subprocess.check_output(argv,cwd=w,env=env,text=True)
        for n in modules:
            shutil.copyfile(here/(n+'.lean'),w/(n+'.lean'))
            d=[Path(s) for s in call(sdk/'lean','--deps',n+'.lean').splitlines()]
            expected = {line.partition(' ')[2].replace('.', '/')+'.olean' for line in (w/(n+'.lean')).read_text().splitlines() if line.startswith('import ')}
            actual = {x.relative_to(w).as_posix() if x.is_relative_to(w) else x.relative_to(lower).as_posix() for x in d if x.is_relative_to(w) or x.is_relative_to(lower)}
            assert expected==actual, (n,expected,actual)
            for x in d:
                if x.is_relative_to(lower): assert x.relative_to(lower).with_suffix('').as_posix().replace('/','.') in bound
                elif x.is_relative_to(w): assert x.stem in modules[:modules.index(n)]
                else: assert x.is_relative_to(sdk.parent), x
            call(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        for n in ('Phase','FileAll'): call(sdk/'leanchecker',n)
        axioms=call(sdk/'lean','-DwarningAsError=true',here/'Audit.lean').splitlines()
        with tarfile.open(here.parents[4]/'fixtures.tar.gz') as a:
            b=bytearray(a.extractfile('base').read())
        assert sha(b)=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
        b[268]=17;struct.pack_into('<HQQ',b,270,8,0x400238,1);b[0x238]=0x85
        (w/'bin').mkdir();(w/'lib').mkdir()
        subprocess.run(['cc','-x','c','-fPIC','-shared','-','-o',w/'lib/long-directory-name'],input=b'int package_observation=917;',check=True)
        dynbytes = 'e58eefb68adaf9837f2fa24958e88119fc4642b7c4ab63522038997ca887b96d'
        execbytes = '1e3becdd15fa37122a7fe553ff69735b30c6ee37b952bad738a4ecdf920d0ad7'
        controls={}
        for kind,tag,expected,ret in [('dyn',3,dynbytes,53),('exec',2,execbytes,0)]:
            b[16]=tag
            src=w/'bin'/kind; out=w/'bin'/(kind+'.out'); src.write_bytes(b);src.chmod(0o755)
            call(sdk/'lean','--run',here/'Actual.lean','--add-needed','$ORIGIN/../lib/long-directory-name','--output',out,src)
            final=out.read_bytes()
            assert sha(final)==expected
            observed=call(sdk/'lean','--run',here/'Probe7558.lean','bin/'+kind,'bin/'+kind+'.out').splitlines()
            assert ('roles=true world-span-counts=[2, 2]' if tag==3 else 'roles=false world-span-counts=[]')==observed[0]
            assert 'same=true retained=true validated=true' in observed[1]
            before=subprocess.run([src]).returncode; after=subprocess.run([out]).returncode
            assert (before,after)==(53,ret)
            controls[kind]=dict(original=sha(b), output=sha(final), size=len(final), before=before,after=after, readers=observed)
            if tag==3:
                probe="import ctypes,sys;l=ctypes.CDLL(sys.argv[1]);print(ctypes.c_ubyte.in_dll(l,'_start').value,ctypes.c_ubyte.in_dll(l,'sampled').value,ctypes.c_int.in_dll(l,'package_observation').value)"
                assert call(sys.executable,'-IS','-c',probe,out).strip()=='133 0 917'
                controls[kind]['exported_sampled_provider']=[133,0,917]
        return dict(revision='7558cd19ac1d9c07e70bc164912b93579b90c236',product=dict(modules=len(bound),directEdges=sum(len(ledger[n]['direct']) for n in bound),physicalLines=sum(len((lower/(n.replace('.','/')+'.lean')).read_bytes().splitlines()) for n in bound)),research={n:dict(source=sha((w/(n+'.lean')).read_bytes()),lines=len((w/(n+'.lean')).read_bytes().splitlines()),olean=sha((w/(n+'.olean')).read_bytes()),oleanBytes=(w/(n+'.olean')).stat().st_size) for n in modules},axioms=axioms,controls=controls)
if __name__=='__main__': print(json.dumps(run(*(Path(x).resolve() for x in sys.argv[1:])),indent=2))
