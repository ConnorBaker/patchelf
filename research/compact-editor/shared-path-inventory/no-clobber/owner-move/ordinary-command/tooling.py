"""Check real GNU debugger and loader observations on two linker-produced DYNAMIC profiles."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess as sp,struct
ref,trial=map(lambda v:Path(v).resolve(),sys.argv[1:3])
def call(*args,cwd=None,env=None):
    return sp.run(args,cwd=cwd,env=env,text=True,capture_output=True,check=True).stdout
with TemporaryDirectory(prefix='patchelf-introspection-') as temp:
    work=Path(temp)
    script=call('ld','-shared','--verbose').split('==================================================')[1]
    needle='  .dynamic        :'; assert script.count(needle)==1
    (work/'ro.ld').write_text(script.replace(needle,'  .dynamic (READONLY) :'))
    (work/'helper.c').write_text('int package_value(void){return RESULT;}')
    (work/'product.c').write_text('extern int package_value(void);int product(void){return package_value();}')
    (work/'main.c').write_text('''#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
#ifndef SONAME
#define SONAME "libproduct.so"
#endif
extern int product(void);
int main(void){
 void *h=dlopen(SONAME,RTLD_NOLOAD|RTLD_NOW);struct link_map *m;if(!h||dlinfo(h,RTLD_DI_LINKMAP,&m))return 1;
 const ElfW(Phdr)*p;int n=dlinfo(h,RTLD_DI_PHDR,&p);if(n<1)return 2;
 uintptr_t tab=0;size_t name=0,needed=0,path=0;
 for(const ElfW(Dyn)*d=m->l_ld;d->d_tag;d++)switch(d->d_tag){
 case DT_SONAME:name=d->d_un.d_val;break;case DT_NEEDED:needed=d->d_un.d_val;break;
 case DT_RUNPATH:path=d->d_un.d_val;break;case DT_STRTAB:tab=d->d_un.d_ptr;break;}
 int adjusted=0;for(int i=0;i<n;i++)if(p[i].p_type==PT_LOAD && m->l_addr+p[i].p_vaddr<=tab &&
     tab<m->l_addr+p[i].p_vaddr+p[i].p_memsz)adjusted=1;
 const char*s=(void*)(tab+(adjusted?0:m->l_addr));Dl_info info;
 if(!dladdr(dlsym(h,"product"),&info)||!info.dli_sname)return 3;
 printf("%s|%s|%s|%s|%s|%d\\n",adjusted?"adjusted":"relative",s+name,s+needed,s+path,info.dli_sname,product());return 0;}''')
    ld='/lib/ld-linux-aarch64.so.1'
    for profile in ['writable','readonly']:
        original=work/profile;original.mkdir(); source=original/'libproduct.so'
        helper='libhelper-subscriber.so';so='librelocated-subscriber.so.9';path='$ORIGIN/providers'
        def provider(folder,answer):
            call('cc','-fPIC','-g','-shared',f'-DRESULT={answer}',work/'helper.c',f'-Wl,-soname,{helper}','-o',folder/helper)
        provider(original,17)
        call('cc','-fuse-ld=bfd','-fPIC','-g','-shared',*([f'-Wl,-T,{work}/ro.ld'] if profile=='readonly' else []),
             work/'product.c',f'-L{original}','-l:'+helper,'-o',source)
        orig=source.read_bytes(); ph=struct.unpack_from('<Q',orig,32)[0];n=struct.unpack_from('<H',orig,56)[0]
        flags=next(struct.unpack_from('<I',orig,ph+56*i+4)[0] for i in range(n) if struct.unpack_from('<I',orig,ph+56*i)[0]==2)
        assert flags==(4 if profile=='readonly' else 6)
        for label,tool in [('original',None),('upstream',ref),('lean',trial)]:
            dest=original if not tool else work/(profile+label)
            if tool:
                dest.mkdir();providers=dest/'providers';providers.mkdir();provider(providers,61)
                out=dest/so;call(tool,'--no-clobber-old-sections','--set-soname',so,'--set-rpath',path,'--output',out,source)
                # Independently elect the original file extents from their section headers.
                directory=struct.unpack_from('<Q',orig,40)[0];count=struct.unpack_from('<H',orig,60)[0]
                sections=[struct.unpack_from('<IIQQQQIIQQ',orig,directory+64*i) for i in range(count)]
                dyn=next(s for s in sections if s[1]==6)
                for s in [dyn,sections[dyn[6]]]: assert orig[s[4]:s[4]+s[5]]==out.read_bytes()[s[4]:s[4]+s[5]]
            else:out=source; providers=original
            env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD')}
            if not tool:env['LD_LIBRARY_PATH']=str(original)
            main=dest/'client'
            call('cc','-fuse-ld=bfd','-g',f'-DSONAME="{out.name}"',work/'main.c',f'-L{dest}','-l:'+out.name,
                 '-Wl,-rpath,$ORIGIN',f'-Wl,-rpath-link,{providers}','-ldl','-o',main)
            listing=call(ld,'--list',main,env=env)
            assert str(out) in listing and str(providers/helper) in listing
            result=call(main,env=env).strip().split('|')
            assert result[1:]==[so if tool else '',helper,path if tool else '','product','61' if tool else '17'],result
            gdb=call('gdb','-q','-nx','-batch','-iex','set auto-load off','-ex','set debuginfod enabled off',
                     '-ex','set disable-randomization off','-ex','set breakpoint pending on','-ex','break package_value',
                     '-ex','run','-ex','info sharedlibrary','-ex','bt 3','-ex','continue','--args',main,env=env)
            assert 'Breakpoint 1, package_value' in gdb and str(out) in gdb and str(providers/helper) in gdb
            assert 'in product (' in gdb and 'in main (' in gdb and 'exited normally' in gdb
            print(profile,label,'source PT_DYNAMIC flags',flags,' | '.join(result),'GNU ld.so --list yes; GDB libraries + breakpoint + caller backtrace yes',flush=True)
