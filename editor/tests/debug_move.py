"""Observe the active DEBUG, string-table pointer and post-startup DYNAMIC permissions."""
import struct

OBSERVER = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    void *h=dlopen(argv[1][0]=='-' ? NULL : argv[1], RTLD_NOW);
    struct link_map *m;
    if (!h || dlinfo(h,RTLD_DI_LINKMAP,&m)) return 2;
    if (argv[1][0]!='-') {
        int (*call)(void)=dlsym(h,"call");
        if (!call || call()!=73) return 3;
    }
    FILE *maps=fopen("/proc/self/maps","r");
    if (!maps) return 4;
    int write=-1, debug=-1, adjusted=-1;
    char line[256], perms[5]; unsigned long lo,hi,raw=strtoul(argv[2],NULL,10);
    while(fgets(line,sizeof(line),maps))
        if(sscanf(line,"%lx-%lx %4s",&lo,&hi,perms)==3 && lo<=(uintptr_t)m->l_ld && (uintptr_t)m->l_ld<hi)
            write=perms[1]=='w';
    for(ElfW(Dyn) *d=m->l_ld;d->d_tag;++d) {
        if(d->d_tag==DT_DEBUG) debug=d->d_un.d_ptr!=0;
        if(d->d_tag==DT_STRTAB) adjusted=d->d_un.d_ptr==m->l_addr+raw;
    }
    printf("%d %d %d\n",debug,write,adjusted);
}
"""

def check(reference, editor, case, run):
    location=case/'debug-package';location.mkdir()
    provider=location/'provider.so'
    run(['cc','-shared','-nostdlib','-fPIC','-Wl,-soname,provider.so','-x','c','-','-o',provider],data='int value(void){return 73;}')
    runner=case/'reader'
    run(['cc','-x','c','-','-ldl','-o',runner],data=OBSERVER)
    for executable in (False,True):
        for relro in (False,True):
            src=location/'input'
            flags='-Wl,-z,'+('relro' if relro else 'norelro')+',-z,separate-code,--spare-dynamic-tags='+str(int(executable))
            if executable:
                run(['cc','-fuse-ld=bfd','-fPIE','-pie',flags,'-x','c','-','-ldl','-o',src],data=OBSERVER)
            else:
                run(['cc','-fuse-ld=bfd','-shared','-nostdlib','-fPIC',flags,'-Wl,-z,now,-rpath,$ORIGIN','-x','c','-','-x','none',
                     '-L'+str(location),'-l:provider.so','-o',src],data='extern int value(void);int call(void){return value();}')
            def table(path):
                b=path.read_bytes()
                offset,=struct.unpack_from('<Q',b,32)
                stride,n=struct.unpack_from('<HH',b,54)
                ph=[struct.unpack_from('<II6Q',b,offset+i*stride) for i in range(n)]
                d=next(p for p in ph if p[0]==2)
                return d[2],list(struct.iter_unpack('<QQ',b[d[2]:d[2]+d[5]]))
            off,rows=table(src)
            assert [t for t,v in rows].index(0)==len(rows)-1
            if executable:
                b=bytearray(src.read_bytes());idx=next(i for i,(t,v) in enumerate(rows) if t==21)
                struct.pack_into('<Q',b,off+16*idx,16);src.write_bytes(b)
            def observe(path):
                val=next(v for t,v in table(path)[1] if t==5)
                return run([path if executable else runner,'-' if executable else path,str(val)]).stdout.strip()
            assert observe(src)==f'-1 {int(not relro)} 1'
            for tool in (reference,editor):
                for keep in (False,True):
                    out=location/'output';out.write_bytes(b'sentinel');out.chmod(0o755)
                    cmd=[tool,*(['--no-clobber-old-sections'] if keep else []),'--add-debug-tag','--output',out,src]
                    event=run(cmd,ok=False)
                    if relro and tool==editor and event.returncode:
                        assert out.read_bytes()==b'sentinel'
                    else:
                        assert event.returncode==0
                        writable = int(tool == reference or not relro)
                        assert observe(out)==f'{int(executable)} {writable} 1'
