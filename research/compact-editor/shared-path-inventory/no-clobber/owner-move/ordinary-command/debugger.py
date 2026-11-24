"""Observe an actual main-program DT_DEBUG write and a passive DSO row separately."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess as sp
ref,candidate=map(lambda s:Path(s).resolve(),sys.argv[1:])
def run(*a,ok=True):
    return sp.run(a,check=ok,text=True,capture_output=True)
with TemporaryDirectory(prefix='patchelf-main-debugger-') as tmp:
    d=Path(tmp);src=d/'debug.c'
    src.write_text('''#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
int main(int argc,char**argv){void*h=dlopen(argc==1?NULL:argv[1],RTLD_NOW);struct link_map*m;if(!h||dlinfo(h,RTLD_DI_LINKMAP,&m))return 1;
 for(ElfW(Dyn)*d=m->l_ld;d->d_tag;d++)if(d->d_tag==DT_DEBUG){printf("%d\\n",d->d_un.d_ptr!=0);return 0;}return 2;}''')
    main=d/'client';run('cc','-fPIE','-pie','-g',src,'-ldl','-o',main)
    passive=d/'passive.so'
    run('cc','-fPIC','-shared','-g',src,'-ldl','-o',passive)
    # The ordinary upstream operation supplies the row in an otherwise conventional shared library.
    run(ref,'--add-debug-tag',passive)
    for name,source,expected in [('main',main,'1'),('dso',passive,'0')]:
        def probe(file):
            return run(file).stdout.strip() if name=='main' else run(main,file).stdout.strip()
        assert probe(source)==expected
        for label,tool in [('reference',ref),('proposal',candidate)]:
            out=d/(name+label);out.write_bytes(b'sentinel')
            r=run(tool,'--no-clobber-old-sections','--set-rpath','$ORIGIN','--output',out,source,ok=False)
            if r.returncode:
                assert out.read_bytes()==b'sentinel'
                print(name,label,'refused',r.stderr.strip())
            else:
                out.chmod(0o755);v=probe(out)
                print(name,label,expected,'->',v)
                if label=='reference' or (name=='dso' and label=='proposal'): assert v==expected
            if label=='proposal':assert (r.returncode==0)==(name=='dso')
