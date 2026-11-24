"""Compare the original elected named and linked tables of a pathless DSO."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,struct,subprocess as sp
repo,tool=map(lambda s:Path(s).resolve(),sys.argv[1:])
sys.path.insert(0,str(repo/'editor/tests'))
from comparison import sections
from named_paths import independent_pool
def run(*args,check=True):return sp.run(args,capture_output=True,text=True,check=check)
with TemporaryDirectory(prefix='patchelf-first-split-pool-') as tmp:
    d=Path(tmp);c=d/'lib.c';c.write_text('int package_value(void){return 31;}')
    orig=d/'original.so';run('cc','-fuse-ld=bfd','-shared','-fPIC',c,'-o',orig)
    raw=orig.read_bytes();_,_,ss=sections(raw);dyn=next(s for s in ss if s[1]==6);linked=ss[dyn[6]]
    data=raw[linked[4]:linked[4]+linked[5]]
    for mode,expected in [('rpath','$ORIGIN/new-directory'),('soname','libnew-spelling.so.4')]:
        for matches in [True,False]:
            name=expected if matches else 'x'+expected[1:]
            source=d/'split.so';b=independent_pool(raw,data+name.encode()+b'\0',sections);source.write_bytes(b)
            _,_,owners=sections(b);named=owners[-1];assert named[4]!=linked[4]
            out=d/'new.so';out.write_bytes(b'sentinel')
            r=run(tool,'--no-clobber-old-sections','--set-'+mode,expected,'--output',out,source,check=False)
            print(mode,'matching named spelling',matches,'status',r.returncode,r.stderr.strip(),flush=True)
            if r.returncode:assert not matches and out.read_bytes()==b'sentinel';continue
            assert matches and run(tool,'--print-'+mode,out).stdout==expected+'\n'
            u=out.read_bytes()
            assert all(b[s[4]:s[4]+s[5]]==u[s[4]:s[4]+s[5]] for s in (dyn,named,linked))
            assert run(sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).package_value())',out).stdout=='31\n'
