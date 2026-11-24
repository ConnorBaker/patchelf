"""Exercise the same public command across both old-section modes, with related public options."""
from pathlib import Path
import os
import struct
import sys
import tempfile

from packages import fixtures, run, table
from protection import CODE

def check(work,tests,proofs,reference,previous,candidate):
    sys.path.insert(0,str(tests))
    from debug_permissions import GUEST
    p=fixtures(work,GUEST)
    source=p/'plain.so'
    ref=source.read_bytes()
    _,d,_,old,_=table(ref)
    # A debugger or application can examine the actual active pointer word through l_ld.
    # Compare its raw and relocated valuation independently of the registered old address.
    probe=work/'pointer'
    run('cc','-x','c','-','-ldl','-o',probe,data=r"""
#define _GNU_SOURCE
#include <link.h>
#include <dlfcn.h>
#include <stdlib.h>
#include <stdio.h>
int main(int argc,char **argv){
    void *h=dlopen(argv[1],RTLD_NOW);struct link_map *m=0;
    if(!h || dlinfo(h,RTLD_DI_LINKMAP,&m))return 2;
    unsigned long raw=strtoul(argv[2],0,10);
    for(ElfW(Dyn) *d=m->l_ld;d->d_tag;++d) if(d->d_tag==DT_STRTAB){
      unsigned long p=d->d_un.d_ptr;
      puts(p==raw?"raw":p==m->l_addr+raw?"biased":"different");return 0;}
    return 3;
}""")
    pointer=lambda file: run(probe,file,str(next(v for t,v in table(file.read_bytes())[3] if t==5))).stdout.strip()
    assert pointer(source)=='biased'
    for label,tool in [('upstream',reference),('previous',previous),('candidate',candidate)]:
        for keep in [False,True]:
            guard=['--no-clobber-old-sections'] if keep else []
            options=[[],['--no-default-lib'],['--build-resolution-cache'],['--page-size','4096'],['--page-size','65536']]
            for i,extra in enumerate(options):
                file=p/'published'
                file.write_bytes(b'sentinel')
                args=[tool,*guard,*extra,'--add-debug-tag','--output',file,source]
                bare=run(*args,check=False)
                initial=file.read_bytes()
                file.write_bytes(b'sentinel')
                visible=run(args[0],'--print-needed',*args[1:],check=False)
                assert bare.stdout=='' and visible.stdout=='libactual.so\n'
                assert bare.returncode==visible.returncode and file.read_bytes()==initial
                if label=='previous':
                    assert bare.returncode and initial==b'sentinel'
                    continue
                assert bare.returncode==0,bare.stderr
                _,_,_,rs,_=table(initial)
                assert [t for t,v in rs].count(21)==1 and run(work/'load',file,'0').stdout=='73 0 -1\n'
                if extra==['--no-default-lib']:
                    assert next(v for t,v in reversed(rs) if t==0x6ffffffb) & 2048
                if extra==['--build-resolution-cache']:
                    assert b'libactual.so\0?$ORIGIN/lib\0\0' in initial
                if keep:
                    prior=ref
                    if extra==['--no-default-lib']:
                        phase=p/'flag-stage'
                        run(tool,*guard,*extra,'--output',phase,source)
                        prior=phase.read_bytes()
                    _,site,_,_,_=table(prior)
                    assert initial[site[2]:site[2]+site[5]]==prior[site[2]:site[2]+site[5]],(label,extra)

                if i==0:
                    active=pointer(file)
                    print(label,'keep',keep,'active STRTAB',active)
                    assert active=='biased'
                    os.utime(file,ns=(100000000000,100000000000))
                    run(tool,*guard,'--add-debug-tag',file)
                    assert file.read_bytes()==initial and file.stat().st_mtime_ns==100000000000
            print(label,'keep',keep,'five command and print pairs; repeat checked on each success')
    assert pointer(p/'default.so')=='biased'
    dst=p/'refused'
    for keep in (False,True):
        guard=['--no-clobber-old-sections'] if keep else []
        for label,tool in [('upstream',reference),('candidate',candidate)]:
            dst.write_bytes(b'sentinel')
            event=run(tool,*guard,'--add-debug-tag','--output',dst,p/'default.so',check=False)
            if label=='candidate': assert event.returncode and dst.read_bytes()==b'sentinel'
            else: assert event.returncode==0 and pointer(dst)=='biased'
    passive=p/'default-readonly.so'
    assert pointer(passive)=='raw'
    for tool in (candidate,reference):
        for keep in (False,True):
            guard=['--no-clobber-old-sections'] if keep else []
            run(tool,*guard,'--add-debug-tag','--output',dst,passive)
            assert pointer(dst)=='raw' and run(work/'load',dst,'0').stdout=='73 0 -1\n'
    for name in ['plain.so','raw.so','default-readonly.so']:
        src=p/name;out=p/'projected'
        run(candidate,'--add-debug-tag','--output',out,src)
        print(name,run('lean','--run',proofs/'Verify.lean',src,out).stdout.strip())
    main=p/'full-main'
    run('cc','-fPIE','-pie','-fuse-ld=bfd','-Wl,-z,norelro,-z,separate-code,--spare-dynamic-tags=1',
        '-x','c','-','-o',main,data=CODE)
    data=bytearray(main.read_bytes());_,d,_,rs,spare=table(data)
    assert spare==0
    k=next(i for i,(t,_) in enumerate(rs) if t==21)
    struct.pack_into('<Q',data,d[2]+16*k,16);main.write_bytes(data)
    out=p/'projected'
    run(candidate,'--add-debug-tag','--output',out,main)
    print(main.name,run('lean','--run',proofs/'Verify.lean',main,out).stdout.strip())
    # Same argv when an earlier print succeeded but DEBUG must decline. No write.
    file=p/'sentinel'
    for keep in (False,True):
        flags=['--no-clobber-old-sections'] if keep else []
        file.write_bytes(b'sentinel')
        q=run(candidate,'--print-needed',*flags,'--add-debug-tag','--output',file,p/'biased.so',check=False)
        assert q.returncode and q.stdout=='libactual.so\n' and file.read_bytes()==b'sentinel'

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp),*(Path(x).resolve() for x in sys.argv[1:]))
