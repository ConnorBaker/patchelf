"""Read one exported byte, its C string, and the same original VA in the running gold PIE."""
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
rows = runpy.run_path(str(HERE/'needed-prefix.py'))['rows']
WIRE = b'rq8m9bazipy2wp26725avkb9cfy2cq7m' + b'x'*16
OLD = b'$ORIGIN/a:' + WIRE
ADD = '$ORIGIN/b:' + 'r'*197


def check(work, selected, coarse, retiring, broader):
    def run(*args, **opts):
        return sp.run(args,cwd=work,capture_output=True,**opts)

    (work/'version').write_text('LIBDEP_1.0 { global: dep_value; local: *; };\n')
    for directory,n in [('a',42),('b',73)]:
        (work/directory).mkdir()
        run('cc','-shared','-fPIC','-Wl,-soname,libdep.so.0','-Wl,--version-script=version','-x','c','-',
            '-o',directory+'/libdep.so.0',input=f'int dep_value(void){{return {n};}}'.encode(),check=True)
    run('cc','-fPIC','-x','c','-c','-','-o','witness.o',input=b'unsigned char witness=1;',check=True)
    app = work/'app'
    run('c++','-O0','-pie','-fPIE','-fuse-ld=gold','-Wl,-E,-z,max-page-size=0x4000',HERE/'gold-root-client.cpp',
        'witness.o','./a/libdep.so.0',b'-Wl,-rpath,'+OLD,'-o',app,check=True)
    def geometry(raw):
        ss=[s for _,s in rows(raw)[1]]
        pool_index=next(s[6] for s in ss if s[1]==6)
        fields=[]
        for s in ss:
            if s[1] in (11,2):
                ns=ss[s[6]][4]
                for p in range(s[4],s[4]+s[5],24):
                    i,=struct.unpack_from('<I',raw,p)
                    if raw[ns+i:ns+i+8]==b'witness\0': fields.append(p)
        assert len(fields)==2
        return ss[pool_index],pool_index,fields
    raw=app.read_bytes()
    pool,ordinal,fields=geometry(raw)
    index=raw[pool[4]:pool[4]+pool[5]].index(WIRE+b'\0')
    address=pool[3]+index
    watch=b'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
static int read_it(struct dl_phdr_info *i,size_t size,void *d){
  if(*i->dlpi_name) return 0;
  unsigned char *w=dlsym(RTLD_DEFAULT,"witness"),*o=(unsigned char*)(i->dlpi_addr+HERE);
  fprintf(stderr,"READ %u %d %u %d\\n",*w,!strncmp((char*)w,WIRE,sizeof(WIRE)),*o,!strncmp((char*)o,WIRE,sizeof(WIRE)));
  return 1;
}
__attribute__((constructor)) static void report(void){dl_iterate_phdr(read_it,0);}
'''.replace(b'HERE',str(address).encode()).replace(b'WIRE',b'"'+WIRE+b'"')
    run('cc','-shared','-fPIC','-x','c','-','-ldl','-o','watch.so',input=watch,check=True)
    env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
    def live(file, provider, expected):
        for mode in [{},{'LD_BIND_NOW':'1'}]:
            r=sp.run([file],cwd='/',capture_output=True,env=env|mode|{'LD_PRELOAD':str(work/'watch.so')})
            assert r.returncode==0 and r.stdout==str(provider).encode(), r
            assert next(l for l in r.stderr.splitlines() if l.startswith(b'READ ')).split()[1:]==list(map(lambda n:str(n).encode(),expected)), r.stderr
    def edit(tool,src,option,request,ok):
        out=work/(src.name+'-'+option+'-'+str(tools.index(tool)))
        out.write_bytes(b'CANARY')
        r=run(tool,'--print-rpath',option,request,'--output',out,src)
        assert r.stdout==OLD+b'\n' and (r.returncode==0)==ok, r
        if ok:
            out.chmod(0o755)
            expect=(OLD+b':' if option=='--add-rpath' else b'')+request.encode()
            assert run(tool,'--print-rpath',out,check=True).stdout==expect+b'\n'
        else: assert out.read_bytes()==b'CANARY'
        return out
    marked=work/'marked'
    bs=bytearray(raw)
    for p in fields: struct.pack_into('<HQQ',bs,p+6,ordinal,address,1)
    marked.write_bytes(bs); marked.chmod(0o755)
    live(marked,42,(WIRE[0],1,WIRE[0],1))
    tools=[selected,coarse,retiring,broader]
    for t in tools:
        present=t!=selected
        regular=edit(t,app,'--add-rpath',ADD,present)
        if present: live(regular,42,(1,0,WIRE[0] if t==coarse else 88,int(t==coarse)))
        direct=edit(t,marked,'--set-rpath','$ORIGIN/b',True)
        complete=int(t!=broader)
        live(direct,73,(WIRE[0],complete,WIRE[0],complete))
        bound=edit(t,marked,'--add-rpath',ADD,t==broader)
    live(bound,42,(WIRE[0],0,WIRE[0],0))
    new=bytearray(bound.read_bytes())
    fresh,j,words=geometry(new)
    assert len(raw)==len(new) and j==ordinal and fresh[4]!=pool[4]
    for p in words:
        assert struct.unpack_from('<HQQ',new,p+6)==(ordinal,address,1)
        struct.pack_into('<Q',new,p+8,fresh[3]+index)
    witness=work/'solved'
    for old,fresh_name in [(True,False),(False,True),(True,True)]:
        out=new.copy()
        for site,keep in [(pool[4]+index,old),(fresh[4]+index,fresh_name)]:
            assert out[site:site+len(WIRE)+1]==WIRE[:1]+b'X'*(len(WIRE)-1)+b'\0'
            if keep: out[site:site+len(WIRE)+1]=WIRE+b'\0'
        witness.write_bytes(out); witness.chmod(0o755)
        live(witness,42,(WIRE[0],int(fresh_name),WIRE[0],int(old)))
    assert run(selected,'--print-rpath',witness,check=True).stdout==OLD+b':'+ADD.encode()+b'\n'
    (work/'a/libdep.so.0').rename(work/'withdrawn')
    live(witness,73,(WIRE[0],1,WIRE[0],1))
    print(f'{len(raw)} bytes; original fixed VA {address:#x}, transported symbol {fresh[3]+index:#x}; two independent {len(WIRE)+1}-byte C strings')

if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='elf-gold-string-') as directory:
        check(Path(directory),*(Path(p).resolve() for p in sys.argv[1:]))
