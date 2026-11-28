"""Compare two detached first-BUILD constructions on one moved Nix libpng.
Usage: python3 -B detached-first.py ROOT PINNED_CPP SELECTED GENERAL DORMANT [NARROW_THEORY]
"""
from pathlib import Path
import hashlib, os, runpy, shutil, struct, subprocess, sys, tempfile

HERE = Path(__file__).resolve().parent
if __name__ == '__main__':
    ROOT, CPP, OLD, GENERAL, DORMANT = map(Path.resolve, map(Path, sys.argv[1:6]))
    THEORY = Path(sys.argv[6]).resolve() if len(sys.argv)>6 else None
else:
    ROOT = HERE.parents[1]
P = runpy.run_path(str(ROOT/'research/denotation/package-binding/joint/nix-libpng.py'))
DEAD = runpy.run_path(str(ROOT/'research/denotation/package-binding/joint/selected-shrink.py'))['OBSOLETE']
PIXEL = bytes.fromhex('89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489'
                      '0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082')
SPAN = """#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>

static int backing(const char *path, unsigned long address) {
  struct stat file;
  FILE *maps = fopen("/proc/self/maps", "r");
  if (!maps || stat(path, &file)) return 1;
  char line[4096], perms[5];
  unsigned long start, end, offset, inode;
  unsigned int major, minor;
  while (fgets(line, sizeof line, maps)) {
    if (sscanf(line, "%lx-%lx %4s %lx %x:%x %lu", &start, &end, perms,
               &offset, &major, &minor, &inode) != 7 || address < start || address >= end) continue;
    if (makedev(major, minor) == file.st_dev && inode == file.st_ino)
      printf("package %s %lu\\n", perms, offset + address - start);
    else puts("other mapping");
    return 0;
  }
  puts("unmapped");
  return 0;
}

int main(int argc,char **argv) {
  void *h=dlopen(argv[1],RTLD_NOW); struct link_map *m;
  if(!h || dlinfo(h,RTLD_DI_LINKMAP,&m)) return 1;
  unsigned long address = m->l_addr + strtoul(argv[2],0,0);
  if (!strcmp(argv[3],"backing")) return backing(argv[1],address);
  size_t n=strtoul(argv[3],0,0);
  return fwrite((const void *)address,1,n,stdout)==n?0:2;
}
"""

def command(*args): return P['cmd'](*args).stdout

def sections(b):
    start = struct.unpack_from('<Q',b,40)[0]
    step,count,names = struct.unpack_from('<HHH',b,58)
    rows = [struct.unpack_from('<IIQQQQIIQQ',b,start+i*step) for i in range(count)]
    label = rows[names]
    pool = bytes(b[label[4]:label[4]+label[5]])
    return [(i,start+i*step,r,pool[r[0]:].split(b'\0',1)[0]) for i,r in enumerate(rows)]

def build(tool,src,out):
    out.write_bytes(b'protected output')
    result=P['cmd'](tool,'--build-resolution-cache','--output',out,src,check=False)
    if result.returncode: assert out.read_bytes()==b'protected output',result
    return result.returncode==0

def prepare(w,cpp,selected):
    (w/'notes.h').write_text(runpy.run_path(str(ROOT/'editor/tests/resolution_note.py'))['NOTES'])
    command('cc','-O2','-I',w,P['KIT']/'png-reader.c','-ldl','-o',w/'readpng')
    (w/'span.c').write_text(SPAN)
    command('cc',w/'span.c','-ldl','-o',w/'span')
    (w/'pixel').write_bytes(PIXEL)
    d=w/'prefix'; (d/'lib').mkdir(parents=True)
    shutil.copyfile(P['ALTERNATE'],d/'lib/libz.so.1')
    command(cpp,'--set-rpath',DEAD+':$ORIGIN/lib','--output',d/'old.so',P['SOURCE'])
    command(cpp,'--build-resolution-cache','--output',d/'cached.so',d/'old.so')
    for case,original in [('plain','old.so'),('erased','cached.so')]:
        command(selected,'--shrink-rpath','--output',d/(case+'.so'),d/original)
    d=d.rename(w/'moved')
    def guest(f,library_path=None):
        env=P['ENV']|{'LD_DEBUG':'bindings'}
        if library_path is not None: env['LD_LIBRARY_PATH']=str(library_path)
        proc=P['cmd'](w/'readpng',f,w/'pixel',env=env)
        lines=proc.stdout.splitlines()
        bound=[s.split(" [0] to ")[1].split(" [0]:")[0] for s in proc.stderr.splitlines()
               if "binding file "+str(f)+" [0] to " in s and "normal symbol `inflate'" in s]
        assert len(bound)==1 and Path(bound[0]).samefile(d/'lib/libz.so.1')
        assert 'pixel 112233ff' in lines and 'zlib 1.3.1' in lines
        found=next(row[9:] for row in lines if row.startswith('provider '))
        assert Path(found).samefile(d/'lib/libz.so.1')
        return [row[6:] for row in lines if row.startswith('cache ')]
    def span(f,base,n):
        return subprocess.check_output([w/'span',f,str(base),str(n)])
    source=(d/'erased.so').read_bytes()
    headers=sections(source)
    _,label,entry,_=next(h for h in headers if h[3]==b'.shstrtab')
    _,reserved,_,_=next(h for h in headers if h[0] and h[2][1]==0)
    ph,=struct.unpack_from('<Q',source,32); phsize,phnum=struct.unpack_from('<HH',source,54)
    slot=next(ph+i*phsize for i in range(phnum) if struct.unpack_from('<I',source,ph+i*phsize)==(0,))
    for name,va in [('labels',4096),('header',32),('slot',slot)]:
        data=bytearray(source);struct.pack_into('<Q',data,label+16,va);(d/(name+'.so')).write_bytes(data)
    index=next(h[0] for h in headers if h[1]==reserved)
    sym=next(h[2] for h in headers if h[3]==b'.symtab');data=bytearray(source)
    row=next(i for i in range(sym[4],sym[4]+sym[5],sym[9]) if data[i+4]&15==3)
    struct.pack_into('<H',data,row+6,index);(d/'symbol.so').write_bytes(data)
    return d,guest,span,entry,slot

def exercise(w):
    d,guest,span,entry,slot=prepare(w,CPP,OLD)
    for case,va,shared,narrow,cpp_live in [('plain',None,True,False,True),('erased',entry[3],True,True,False),
        ('labels',4096,True,True,True),('header',32,False,True,False),('slot',slot,True,False,False),
        ('symbol',None,True,False,True)]:
        src=d/(case+'.so');assert not guest(src)
        named=P['fields'](src); assert not named['cache_section']
        for label,tool,expected in [('selected',OLD,False),('cpp',CPP,True),('general',GENERAL,shared),('dormant',DORMANT,narrow)]:
            f=d/(case+'-'+label+'.so');ok=build(tool,src,f)
            assert ok==expected,(case,label,ok,expected)
            if not ok:continue
            record=guest(f);assert len(record)==1 and P['fields'](f)['cache_section']
            if va is not None:
                exact=span(f,va,entry[5])==span(src,va,entry[5])
                assert exact==(cpp_live if label=='cpp' else True),(case,label,exact)
            for tool in (CPP,OLD):
                repeat=d/'repeat.so';assert build(tool,f,repeat) and repeat.read_bytes()==f.read_bytes()
        if THEORY and case in ('plain','erased','labels','header','slot','symbol'):
            args=[src,d/(case+'-dormant.so')] if narrow else [src]
            subprocess.run(['lake','env','lean','--run',HERE/'DormantBuildSource.lean',*args],cwd=THEORY,check=True)
        print(case,{'general':shared,'dormant':narrow},flush=True)
    f=d/'plain-general.so';b=bytearray(f.read_bytes())
    _,hdr,r,_=next(h for h in sections(b) if h[3]==b'.note.nixos.ldcache')
    packet=bytes(b[r[4]:r[4]+r[5]]);copy=(len(b)+3)//4*4
    b.extend(b'\0'*(copy-len(b))+packet);struct.pack_into('<Q',b,hdr+24,copy)
    for label in ('equal','different'):
        if label=='different':b[copy+20]^=1
        g=d/('named-'+label+'.so');g.write_bytes(b)
        assert guest(g)==guest(f)
        for tool in (OLD,CPP):
            ok=build(tool,g,d/'repeat.so');assert ok==(label=='equal')
            if ok:assert (d/'repeat.so').read_bytes()==g.read_bytes()
    original=f.read_bytes()
    padded=d/'padding.so'
    damaged=bytearray(original)
    _,size,_=struct.unpack_from('<III',packet)
    assert size%4 and damaged[r[4]+r[5]-1]==0
    damaged[r[4]+r[5]-1]=1
    padded.write_bytes(damaged)
    assert guest(padded)==guest(f)
    for tool in (OLD,CPP):
        assert build(tool,padded,d/'repeat.so') and (d/'repeat.so').read_bytes()==damaged
    if THEORY:
        subprocess.run(['lake','env','lean','--run',HERE/'DormantBuildSource.lean','--padding',
                        d/'plain.so',padded],cwd=THEORY,check=True)
    print('independently backed named record and unchanged live descriptor checked')

if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-detached-check-') as scratch:exercise(Path(scratch))
