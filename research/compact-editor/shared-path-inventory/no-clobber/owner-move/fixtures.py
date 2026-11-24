"""Two ordinary GNU link products with a fixed original DYNAMIC reader."""
import struct
import subprocess

def table(f):
    data=f.read_bytes();p=struct.unpack_from('<Q',data,40)[0];step,count=struct.unpack_from('<HH',data,58)
    return next(k for i in range(count) if (k:=struct.unpack_from('<IIQQQQIIQQ',data,p+step*i))[1]==6)

def build(d, pointer_address=False):
    def cmd(*args):
        subprocess.run(args,cwd=d,check=True)
    (d/'providers').mkdir()
    (d/'donor.c').write_text('int answer(void){return 37;}\n')
    cmd('cc','-shared','-fPIC','donor.c','-Wl,-soname,libretention-provider.so','-o','providers/libretention-provider.so')
    (d/'importer.c').write_text('#define _GNU_SOURCE\n#include <link.h>\nconst char providers=0;\nextern int answer(void);\nint bound(void){return answer();}\nint old_pointer(void){Dl_info i; dladdr(old_pointer, &i); return _DYNAMIC[FROZEN].d_tag!=DT_STRTAB ? -1 : _DYNAMIC[FROZEN].d_un.d_ptr >= (ElfW(Addr))i.dli_fbase;}\n')
    if pointer_address:
        with (d/'importer.c').open('a') as out:
            out.write("""long fixed_pool(void) {
  Dl_info i;
  dladdr(old_pointer,&i);
  const ElfW(Dyn) *slot=&_DYNAMIC[FROZEN];
  if(slot->d_tag!=DT_STRTAB) return -1;
  return slot->d_un.d_ptr >= (ElfW(Addr))i.dli_fbase ? slot->d_un.d_ptr-(ElfW(Addr))i.dli_fbase : -2;
}
""")
    (d/'guest.ld').write_text('PHDRS { headers PT_PHDR PHDRS; text PT_LOAD FILEHDR PHDRS; }\nSECTIONS { . = SIZEOF_HEADERS + 0x1000; .text : { *(.text) } :text }\n')
    (d/'guest.S').write_text('.global _start\n.text\n_start:\n adrp x8,_DYNAMIC\n add x8,x8,:lo12:_DYNAMIC\n ldrb w0,[x8,#FROZEN]\n mov x8,#93\n svc #0\n.data\n.globl providers\n.type providers,%object\n.size providers,1\nproviders: .byte 1\n')
    for file in ('package.so','guest'):
        frozen=0
        for _ in range(5):
            if file=='guest':
                cmd('cc','-c','-fPIE',f'-DFROZEN={frozen}','guest.S','-o','guest.o')
                cmd('cc','-nostdlib','-fPIE','-pie','-Wl,--no-dynamic-linker,-Tguest.ld,--export-dynamic,--build-id=none','guest.o','-o',file)
            else:cmd('cc','-O2','-shared','-fPIC',f'-DFROZEN={frozen}','importer.c','-Lproviders','-lretention-provider','-ldl','-Wl,--build-id=none','-o',file)
            f=d/file;q=table(f);b=f.read_bytes();tags=[t for t,v in struct.iter_unpack('<QQ',b[q[4]:q[4]+q[5]])]
            new=tags.index(0)*16 if file=='guest' else tags.index(5)
            if new==frozen:break
            frozen=new
        print(file,'source VA/file/size',q[3:6],'compiled operand',frozen,flush=True)

