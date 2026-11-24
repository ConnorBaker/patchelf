"""Relocate a GNU package. Observe DYNAMIC via the loaded object and via a fixed, linked address."""
from pathlib import Path
import os,struct,subprocess,tempfile,sys

def run(*cmd,check=True,data=None,env=None):
    return subprocess.run(cmd,check=check,input=data,capture_output=True,text=True,env=env)

def sections(b):
    off=struct.unpack_from('<Q',b,40)[0]
    width,n=struct.unpack_from('<HH',b,58)
    return [struct.unpack_from('<II4QII2Q',b,i) for i in range(off,off+width*n,width)]

def table(b):
    ph=struct.unpack_from('<Q',b,32)[0]
    width,n=struct.unpack_from('<HH',b,54)
    ps=[(i,struct.unpack_from('<II6Q',b,i)) for i in range(ph,ph+n*width,width)]
    i,d=next((i,p) for i,p in ps if p[0]==2)
    owner=next(p for _,p in ps if p[0]==1 and p[3]<=d[3] and d[3]+d[5]<=p[3]+p[5])
    rows=list(struct.iter_unpack('<QQ',b[d[2]:d[2]+d[5]]))
    stop=next(j for j,(t,v) in enumerate(rows) if t==0)
    return i,d,owner,rows[:stop+1],len(rows)-stop-1

def enroll(path):
    body=bytearray(path.read_bytes()); ss=sections(body)
    di=next(i for i,s in enumerate(ss) if s[1]==6)
    matches=[]
    for sym in (s for s in ss if s[1] in (2,11)):
        names=ss[sym[6]][4]
        for p in range(sym[4],sym[4]+sym[5],24):
            ix=struct.unpack_from('<I',body,p)[0]
            if not body.startswith(b'watched\0',names+ix): continue
            body[p+4]=(body[p+4]&0xf0)|1
            struct.pack_into('<H',body,p+6,di)
            struct.pack_into('<Q',body,p+16,8)
            matches.append(struct.unpack_from('<Q',body,p+8)[0])
    assert matches and len(set(matches))==1
    path.write_bytes(body)
    return matches[0]

CONSUMER=r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdint.h>
int main(int argc,char**argv){
  void *h=dlopen(argv[1],RTLD_NOW); struct link_map *m;
  if(!h){puts(dlerror());return 1;} if(dlinfo(h,RTLD_DI_LINKMAP,&m)) return 2;
  int (*call)(void)=dlsym(h,"call"); if(!call)return 3;
  uintptr_t (*watch)(void)=dlsym(h,"read_watched");
  long debug=-1;for (ElfW(Dyn)*d=m->l_ld; d->d_tag; ++d) if(d->d_tag==DT_DEBUG) debug=(d->d_un.d_ptr!=0);
  unsigned long long value=strtoull(argv[2],NULL,10);
  int fixed=watch?(watch()==value?0:(watch()==(uintptr_t)m->l_addr+value?1:2)):-1;
  printf("%d %ld %d\n",call(),debug,fixed);
}
'''

def fixtures(work,debug_guest):
    original=work/'package';original.mkdir()
    provider=original/'lib';provider.mkdir()
    so=['cc','-fPIC','-shared','-nostdlib','-fuse-ld=bfd','-x','c','-','-x','none']
    run(*so,'-Wl,-soname,libactual.so','-o',provider/'libactual.so',data='int which(void){return 73;}')
    run('cc','-x','c','-','-ldl','-o',work/'load',data=CONSUMER)
    code='extern int which(void);int call(void){return which();}'
    watched=code+'extern const volatile unsigned long watched __attribute__((visibility("hidden")));unsigned long read_watched(void){return watched;}'
    def link(p,source,*args):
        run(*so,'-Wl,-z,now,--spare-dynamic-tags=0','-Wl,-rpath,$ORIGIN/lib',*args,
            '-L'+str(provider),'-l:libactual.so','-o',p,data=source)
        b=bytearray(p.read_bytes()); _,d,_,rs,spare=table(b)
        assert not spare and not any(t==21 for t,v in rs)
        struct.pack_into('<Q',b,d[2]+(len(rs)-1)*16+8,133); p.write_bytes(b)
    link(original/'plain.so',code,'-Wl,-z,norelro,-z,separate-code')
    link(original/'default.so',code)
    ro=bytearray((original/'default.so').read_bytes())
    loc,entry,_,_,_=table(ro)
    struct.pack_into('<I',ro,loc+4,entry[1]&~2)
    (original/'default-readonly.so').write_bytes(ro)
    for tag,label in [(5,'biased'),(1,'raw')]:
        p=original/(label+'.so')
        link(p,watched,'-Wl,-z,norelro,-z,separate-code,--defsym,watched=_DYNAMIC')
        _,d,_,rs,_=table(p.read_bytes())
        index=next(i for i,(t,_) in enumerate(rs) if t==tag)
        offset=index*16+8
        link(p,watched,f'-Wl,-z,norelro,-z,separate-code,--defsym,watched=_DYNAMIC+{offset}')
        _,d,_,rs,_=table(p.read_bytes())
        assert rs[index][0]==tag and enroll(p)==d[3]+offset
    # BFD puts DEBUG in PIE output. Replace it by a harmless ignored operand while
    # leaving the zero-spare, GNU-linked original program and its original NULL intact.
    for label,protection in [('probe','norelro'),('probe-relro','relro')]:
        main=original/label
        run('cc','-nostdlib','-fPIE','-fno-stack-protector','-fuse-ld=bfd','-pie',
            f'-Wl,-z,{protection},--spare-dynamic-tags=0','-x','c','-','-o',main,data=debug_guest)
        b=bytearray(main.read_bytes()); loc,d,load,rs,spare=table(b)
        ix=next(i for i,(t,v) in enumerate(rs) if t==21)
        assert spare==0
        struct.pack_into('<Q',b,d[2]+16*ix,16); struct.pack_into('<Q',b,d[2]+16*(len(rs)-1)+8,133)
        main.write_bytes(b)
        readonly=bytearray(b); struct.pack_into('<I',readonly,loc+4,d[1]&~2)
        (original/(label+'-readonly')).write_bytes(readonly);(original/(label+'-readonly')).chmod(0o755)
    moved=work/'relocated-package';original.rename(moved)
    return moved

def matrix(work,tools,guest,report=print):
    p=fixtures(work,guest)
    env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
    published=[]
    for source in sorted(p.iterdir()):
        if source.is_dir():continue
        b=source.read_bytes();_,d,load,rs,spare=table(b)
        ismain=source.name.startswith('probe')
        arg=next((v for t,v in rs if t==({'biased.so':5,'raw.so':1}.get(source.name))),0)
        def observed(path):
            return run(path,check=False,env=env).returncode if ismain else run(work/'load',path,str(arg),check=False,env=env).stdout.strip()
        initial=observed(source)
        assert initial==({'biased.so':'73 -1 1','raw.so':'73 -1 0','plain.so':'73 -1 -1','default.so':'73 -1 -1','default-readonly.so':'73 -1 -1'}.get(source.name,40)),(source,initial)
        report((source.name,'original',d[1],load[1],initial))
        for name,tool in tools:
            for keep in (False,True):
                out=p/'output'
                out.write_bytes(b'sentinel');out.chmod(0o755)
                flags=['--no-clobber-old-sections'] if keep else []
                q=run(tool,*flags,'--add-debug-tag','--output',out,source,check=False,env=env)
                expected = name=='c++' or name=='new' and source.name in ('plain.so','raw.so','default-readonly.so')
                assert (q.returncode==0)==expected,(name,source.name,keep,q.stderr)
                if q.returncode:
                    assert out.read_bytes()==b'sentinel'
                    report((source.name,name,keep,'refused',q.stderr.strip()))
                else:
                    bo=out.read_bytes();_,dt,back,rows,extra=table(bo)
                    assert rows[-1]==(0,133) and [t for t,v in rows]==[21]+[t for t,v in rs]
                    old=(bo[d[2]:d[2]+d[5]]==b[d[2]:d[2]+d[5]])
                    result=observed(out)
                    if keep or name=='new': assert old
                    if ismain: assert result==42
                    if source.name in ('plain.so','default.so','default-readonly.so'): assert result=='73 0 -1'
                    if source.name=='raw.so': assert result==('73 0 0' if old else '73 0 2')
                    if source.name=='biased.so': assert result==('73 0 0' if keep else '73 0 2')
                    if source.name=='plain.so':
                        kept=p/f'after-{name}-{keep}.so'
                        kept.write_bytes(bo);published.append(kept)
                    report((source.name,name,keep,'accepted','PT_DYNAMIC',dt[1],'LOAD',back[1],'stored',old,'outcome',result))
                out.unlink()
    (p/'lib/libactual.so').rename(p/'lib/withdrawn.so')
    for path in [p/'plain.so',*published]:
        missing=run(work/'load',path,'0',env=env,check=False)
        assert missing.returncode==1 and 'libactual.so' in missing.stdout
    report(('withdrawn',len(published)+1,'fresh processes lost the original provider'))
if __name__=='__main__':
    tests,ref,old,new=map(lambda s:Path(s).resolve(),sys.argv[1:])
    sys.path.insert(0,str(tests))
    from debug_permissions import GUEST
    with tempfile.TemporaryDirectory() as tmp:matrix(Path(tmp),[('c++',ref),('old',old),('new',new)],GUEST)
