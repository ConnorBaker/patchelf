"""GNU SONAME registration before/after a growing file; same-size and split-owner controls."""
import ctypes
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FAMILY = HERE.parents[2]
NAME = "libreloc" + "q"*171 + ".so.1"

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def call(argv, **kw):
    return subprocess.run(argv, capture_output=True, **kw)

def make(root, native, repo):
    cases = {}
    def edit(directory, source, target, initial, works):
        paths = []
        for tag, flags in [('quiet', []), ('printed', ['--print-soname'])]:
            dest = directory/(tag+'.so')
            dest.write_bytes(b'proof-output-sentinel')
            r = call([native,*flags,'--set-soname',target,'--output',dest,source])
            assert r.stdout == (initial+b'\n' if flags else b'')
            assert (r.returncode == 0) == works, (r.returncode,r.stderr)
            assert works or (dest.read_bytes()==b'proof-output-sentinel' and b'emitted SONAME differs' in r.stderr)
            paths.append(dest)
        assert sha(paths[0]) == sha(paths[1])
        if works:
            assert call([native,'--print-soname',paths[0]],check=True).stdout == target.encode()+b'\n'
        return paths[0]

    for label,pad,live_path in [('1740',1740,False),('1800',1800,False),('growing-runpath',1800,True)]:
        d=root/label
        d.mkdir()
        (d/'provider.c').write_text(f'const unsigned char table[{pad}]={{73}}; int answer(void){{return table[0];}}\n')
        src=d/'original.so'
        call(['cc','-shared','-fPIC','-Wl,-soname,libplain.so.1,-z,max-page-size=4096,--build-id=none'+(',-rpath,$ORIGIN/lib' if live_path else ''),'-o',src,'provider.c'],cwd=d,check=True)
        dst=edit(d,src,NAME,b'libplain.so.1',True)
        compound=d/'compound.so'
        call([native,'--set-soname',NAME,'--remove-rpath','--output',compound,src],check=True)
        assert (sha(compound)!=sha(dst))==live_path
        for p in (src,dst,compound):
            r=call([native,'--print-rpath',p],check=True)
            assert r.stdout==(b'$ORIGIN/lib\n' if live_path and p!=compound else b'\n')
            rows=call(['readelf','-dW',p],check=True).stdout
            assert (b'(RUNPATH)' in rows)==(live_path and p!=compound)
        (d/'consumer.c').write_text('extern int answer(void); int call(void){return answer();}\n')
        consumer=d/'consumer.so'
        call(['cc','-shared','-fPIC','consumer.c',dst,'-o',consumer],cwd=d,check=True)
        assert f'Shared library: [{NAME}]'.encode() in call(['readelf','-dW',consumer],check=True).stdout
        observe='import ctypes as c,sys; p=c.CDLL(sys.argv[1],mode=c.RTLD_GLOBAL); print(p.answer(),flush=True); print(c.CDLL(sys.argv[2]).call())'
        env=dict(os.environ)
        env.pop('LD_LIBRARY_PATH',None);env.pop('LD_PRELOAD',None)
        old=call([sys.executable,'-c',observe,src,consumer],cwd='/',env=env)
        new=call([sys.executable,'-c',observe,dst,consumer],cwd='/',env=env)
        assert old.stdout==b'73\n' and old.returncode and NAME.encode() in old.stderr
        assert new.stdout==b'73\n73\n' and new.returncode==0
        assert call([sys.executable,'-c',observe,compound,consumer],cwd='/',env=env,check=True).stdout==new.stdout
        def shape(p):
            b=p.read_bytes()
            return [len(b),struct.unpack_from('<Q',b,32)[0],struct.unpack_from('<H',b,56)[0]]
        before,after=shape(src),shape(dst)
        assert (after[0]>before[0] and after[1]!=before[1])==(pad==1800)
        cases[label]=dict(original=sha(src),published=sha(dst),compound=sha(compound),before=before,after=after,
            loaderBefore=[73,'missing requested SONAME'],loaderAfter=[73,73],requestedBytes=len(NAME))
    sys.path.insert(0,str(repo/'editor/tests'))
    from comparison import sections
    from named_paths import independent_pool
    spec=importlib.util.spec_from_file_location('ordered_packages',FAMILY/'packages.py')
    pkg=importlib.util.module_from_spec(spec);spec.loader.exec_module(pkg)
    root.mkdir(exist_ok=True)
    original=pkg.build(root,'dynamic')
    pool=pkg.decode(original)[0]
    for ok in [True,False]:
        label='equal-at-target' if ok else 'different-at-target'
        d=root/label;d.mkdir();src=d/'original.so'
        other=pool.replace(b'client.so',b'shared.so')
        if not ok: other=other.replace(b'libanswer.so',b'libqnswer.so')
        src.write_bytes(independent_pool(original.read_bytes(),other,sections))
        for lib in ['libold.so','libanswer.so']: shutil.copyfile(original.parent/lib,d/lib)
        dst=edit(d,src,'libanswer.so',b'shared.so',ok)
        observed=pkg.process(src)
        assert observed[0]==17 and (not ok or pkg.process(dst)==observed)
        path=call([native,'--print-rpath',src],check=True).stdout
        assert path==b'$ORIGIN:long-original-directory\n'
        if ok: assert call([native,'--print-rpath',dst],check=True).stdout==path
        cases[label]=dict(original=sha(src),published=sha(dst) if ok else None,loader=observed,
            oldNamed='shared.so',oldLinked='client.so',emittedNamedAndLinked='libanswer.so' if ok else None,runpath=path.decode().strip())
    return cases
