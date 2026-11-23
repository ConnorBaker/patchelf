"""Check the actual loaded program directory and endian-sensitive dynamic path reads."""
import ctypes
import os
import shutil
import struct
from pathlib import Path


def tool(env, name):
    return os.environ.get(env) or shutil.which(name)


def relative_paths(compact, work, ld, run, reference=None):
    # Both DSOs relocate the same four pointer slots. RELR reads the original
    # word at its destination. RELA reads the explicit addend in the table.
    obj = work/'pointer.o'
    run(['cc','-fPIC','-ffreestanding','-c','-x','c','-','-o',obj],data="""
        #include <elf.h>
        extern const Elf64_Ehdr __ehdr_start __attribute__((visibility("hidden")));
        int live_stack_address(void) {
            const Elf64_Ehdr *h = &__ehdr_start;
            const Elf64_Phdr *p = (const void *)((const char *)h + h->e_phoff);
            for (unsigned i = 0; i < h->e_phnum; ++i)
                if (p[i].p_type == PT_GNU_STACK) return p[i].p_paddr == (Elf64_Addr)h;
            return -1;
        }
        static unsigned char value[] = {53, 0};
        static unsigned char *volatile ptrs[] = {value, value, value, value};
        unsigned at(unsigned i, unsigned n) { return ptrs[i][n]; }
        unsigned length(unsigned i) {
            const unsigned char *p = ptrs[i]; unsigned n = 0;
            while (p[n]) ++n;
            return n;
        }
    """)
    def spelling(file, slot):
        guest = ctypes.CDLL(str(file))
        length = guest.length(slot)
        assert length < 4096
        return bytes(guest.at(slot,n) for n in range(length+1))
    for encoding in ['relr','none']:
        src = work/f'pointer-{encoding}.so'
        run([ld,'-shared','--pack-dyn-relocs='+encoding,'--hash-style=gnu','-soname','watched',
             '-rpath','/old',obj,'-o',src])
        b = bytearray(src.read_bytes())
        assert b[:6]==b'\x7fELF\x02\x01'
        start = struct.unpack_from('<Q',b,40)[0]
        n = struct.unpack_from('<H',b,60)[0]
        ss = list(struct.iter_unpack('<IIQQQQIIQQ',b[start:start+64*n]))
        st = ss[next(s for s in ss if s[1]==6)[6]]
        old = b.index(b'/old\0',st[4],st[4]+st[5])
        if encoding=='relr':
            rel = next(s for s in ss if s[1]==19)
            first, bitmap = struct.unpack_from('<QQ',b,rel[4])
            assert rel[5]==16 and bitmap==15
            # A RELR destination in the GNU_STACK address field makes its
            # load bias visible through the active PHT. A moved copy loses it.
            ph = struct.unpack_from('<Q',b,32)[0]
            nph = struct.unpack_from('<H',b,56)[0]
            ps = list(struct.iter_unpack('<IIQQQQQQ',b[ph:ph+56*nph]))
            writable = ph+56*next(i for i,r in enumerate(ps) if r[0]==1 and r[2]==r[3]==0)+4
            dest = ph+56*next(i for i,r in enumerate(ps) if r[0]==0x6474e551)+24
            # e_shoff (40) is outside the ELF64 PHT. This bitmap selects dest.
            bit = (dest-48)//8+1
            assert dest%8==0 and 0<bit<64
            for label,words in [('data',None),('direct',(dest,1)),('bitmap',(40,1|(1<<bit)))]:
                raw = b.copy()
                raw[writable] |= 2
                if words: struct.pack_into('<QQ',raw,rel[4],*words)
                sample,out = work/f'pht-{label}.so',work/f'pht-{label}-out.so'
                sample.write_bytes(raw);out.write_bytes(b'prior')
                assert ctypes.CDLL(str(sample)).live_stack_address()==int(bool(words))
                edit = run([compact,'--set-rpath','/'+8192*'a','--output',out,sample],ok=False)
                if words: assert edit.returncode and out.read_bytes()==b'prior'
                else:
                    assert not edit.returncode and struct.unpack_from('<Q',out.read_bytes(),32)[0]!=ph
                    assert ctypes.CDLL(str(out)).live_stack_address()==0
            data = next(s for s in ss if s[1]==1 and s[2]&1 and s[3]<=first<s[3]+s[5])
            addends = [data[4]+first-data[3]+8*i for i in range(4)]
            # Outside the elected string pool the original contract is one byte.
            assert ctypes.CDLL(str(src)).at(0,0)==53
            out = work/'pointer-outside.so'
            run([compact,'--set-rpath','watched','--output',out,src])
            assert ctypes.CDLL(str(out)).at(0,0)==53
            broken = b.copy()
            struct.pack_into('<Q',broken,rel[4],1)  # Bitmap with no preceding address.
            bad = work/'pointer-bad.so'
            bad.write_bytes(broken)
            reject = work/'bad.output'
            reject.write_bytes(b'prior')
            assert run([compact,'--set-rpath','watched','--output',reject,bad],ok=False).returncode
            assert reject.read_bytes()==b'prior'
            cases = [(0,0),(0,1),(3,0),(3,1)]
        else:
            rel = next(s for s in ss if s[1]==4)
            machine, = struct.unpack_from('<H',b,18)
            kind = {62:8,183:1027}[machine]
            assert rel[5]==4*24 and all(struct.unpack_from('<Q',b,rel[4]+24*i+8)[0]==kind for i in range(4))
            addends = [rel[4]+24*i+16 for i in range(4)]
            cases = [(3,1)]
        for j,offset in cases:
            variant = work/f'pointer-{encoding}-{j}-{offset}.so'
            raw = b.copy()
            struct.pack_into('<Q',raw,addends[j],st[3]+old-st[4]+offset)
            variant.write_bytes(raw)
            expected = b'/old\0'[offset:]
            assert spelling(variant,j)==expected
            for request in ('watched','/q'):
                out = work/f'{variant.stem}-{request[-1]}.so'
                run([compact,'--set-rpath',request,'--output',out,variant])
                assert run([compact,'--print-rpath',out]).stdout==request+'\n'
                assert spelling(out,j)==expected, (encoding,j,offset,request)
            if reference and encoding=='relr' and j==3:
                # Pinned upstream's fitting /q gives the requested RUNPATH but
                # changes the original string observed through the relocated slot.
                out = work/f'{variant.stem}-upstream.so'
                run([reference,'--set-rpath','/q','--output',out,variant])
                assert run([reference,'--print-rpath',out]).stdout=='/q\n'
                assert spelling(out,j)==b'/q\0'[offset:]


def check(compact, work, source, path, table, run, reference=None):
    raw = source.read_bytes()
    rows, names, base, _ = table(source)
    sh = struct.unpack_from('<I',raw,32)[0]
    n = struct.unpack_from('<H',raw,48)[0]
    sym, = [s for s in struct.iter_unpack('<10I',raw[sh:sh+40*n]) if s[1]==2]
    record = next(i for i in range(sym[4],sym[4]+sym[5],16)
                  if raw[i+12]&15==1 and any(raw[i+14:i+16]) and any(raw[i+8:i+12]))
    host = run([compact,'--print-interpreter',compact]).stdout.strip()
    args = [compact,'--page-size','4096','--set-interpreter',host,'--set-rpath',path]
    for case in ('phoff','ident','existing'):
        b = bytearray(raw)
        if case=='existing':
            # The search path borrows ".so.6" inside the still-required libc name.
            needed = next(v for t,v in rows if t==1)
            struct.pack_into('<II',b,base+8*len(rows),15,needed+4)
        else:
            struct.pack_into('<II',b,record+4,0x8000+(28 if case=='phoff' else 5),1)
        src,out = work/('source-'+case),work/('out-'+case)
        src.write_bytes(b);src.chmod(0o755)
        out.write_bytes(b'prior');out.chmod(0o755)
        r = run([*args,'--output',out,src],ok=False)
        if r.returncode:
            assert case=='phoff' and out.read_bytes()==b'prior',r
            continue
        if case=='phoff': assert out.read_bytes()[28]==raw[28]
        assert sorted(table(out)[1])==sorted([(29,path),*names])
        assert run(['readelf','-WV',out]).stdout.count('Name: GLIBC_2.4')==1
    cc,ld = tool('CLANG','clang'),tool('LD_LLD','ld.lld')
    if ld: relative_paths(compact,work,ld,run,reference)
    if not (cc and ld): return
    qemu = tool('QEMU_ARM','qemu-arm')
    loader = Path(os.environ.get('ARMHF_LOADER','/usr/arm-linux-gnueabihf/lib/ld-linux-armhf.so.3'))
    if qemu and loader.is_file() and (loader.parent/'libc.so.6').is_file():
        root = work/'official-root'
        lib = root/'lib'
        lib.mkdir(parents=True)
        for file in (loader,loader.parent/'libc.so.6'): shutil.copy2(file,lib/file.name)
        alias = root/host.lstrip('/')
        if not alias.exists():
            alias.parent.mkdir(parents=True,exist_ok=True)
            alias.symlink_to(os.path.relpath(lib/loader.name,alias.parent))
        obj = work/'aux.o'
        run([cc,'--target=arm-linux-gnueabihf','-march=armv7-a','-fPIC','-Os','-c','-x','c','-','-o',obj],data=AUX)
        run([ld,'-shared','-o',lib/'aux.so',obj])
        for file in (source,work/'out-ident',work/'out-existing'):
            g = run([qemu,'-L',root,'-E','LD_PRELOAD=/lib/aux.so',file])
            assert (g.stdout,g.stderr)==('Hello world\n','program headers agree\n')
    be = tool('QEMU_ARMEB','qemu-armeb')
    if not be or 'armeb' not in run([cc,'--print-targets']).stdout.split(): return
    root = work/'be-root';root.mkdir()
    obj,main = work/'be.o',work/'be-pie'
    run([cc,'--target=armeb-linux-gnueabi','-march=armv5te','-ffreestanding','-fPIC','-O2','-x','c','-','-o',obj,'-c'],data=PATH_LOADER)
    run([ld,'-m','armelfb_linux_eabi','-shared','-e','_start','-o',root/'loader',obj])
    run([cc,'--target=armeb-linux-gnueabi','-march=armv5te','-x','assembler','-','-o',obj,'-c'],
        data='.arm\n.global _start\n_start: mov r0,#88\n mov r7,#1\n svc #0\n'
             '.data\n.global watched\n.type watched,%object\nwatched: .word 34\n.size watched,4\n')
    run([ld,'-m','armelfb_linux_eabi','-pie','-E','--hash-style=sysv','--dynamic-linker','/loader','-rpath','/old','-o',main,obj])
    out = work/'be-edited'
    run([compact,'--page-size','4096','--force-rpath','--set-rpath',path,'--output',out,main])
    def read_guest(file, tag, name, watched=0):
        value=tag
        for c in name.encode(): value=(value*3+c)%(2**32)
        guest=run([be,'-L',root,file],ok=False)
        assert (guest.returncode,guest.stderr)==(1+((value+watched)%(2**32))%190,''),guest
    read_guest(main,29,'/old')
    read_guest(out,15,path)
    # The exported object now points to the 'o' in /old. One requested name
    # already exists in the pool; the longer spelling needs allocation.
    b=bytearray(main.read_bytes())
    def describe(b):
        base=struct.unpack_from('>I',b,32)[0]
        ss=list(struct.iter_unpack('>10I',b[base:base+40*struct.unpack_from('>H',b,48)[0]]))
        sym=next(s for s in ss if s[1]==11)
        return sym,ss[sym[6]]
    sym,st=describe(b)
    slot=next(i for i in range(sym[4],sym[4]+sym[5],16)
              if b.startswith(b'watched\0',st[4]+struct.unpack_from('>I',b,i)[0]))
    index=b.index(b'/old\0',st[4],st[4]+st[5])+1-st[4]
    struct.pack_into('>II',b,slot+4,st[3]+index,1)
    struct.pack_into('>H',b,slot+14,sym[6])
    main.write_bytes(b)
    read_guest(main,29,'/old',ord('o'))
    for name in ('watched',path):
        run([compact,'--force-rpath','--set-rpath',name,'--output',out,main])
        raw=out.read_bytes()
        _,fresh=describe(raw)
        assert (fresh[3]==st[3])==(name=='watched')
        assert raw[st[4]+index]==raw[fresh[4]+index]==ord('o')
        read_guest(out,15,name,ord('o'))


AUX = r"""
extern unsigned long getauxval(unsigned long);
extern int open(const char *,int), pread(int,void *,unsigned,int), memcmp(const void *,const void *,unsigned);
extern int write(int,const void *,unsigned); extern void _exit(int);
__attribute__((constructor)) static void check(void) {
    unsigned char h[52], table[2048]; int fd=open("/proc/self/exe",0);
    if (fd<0 || pread(fd,h,52,0)!=52) _exit(91);
    unsigned n=h[44]+256*h[45],off=h[28]+256*h[29]+65536*h[30]+16777216u*h[31];
    if (32*n>sizeof(table) || getauxval(4)!=32 || getauxval(5)!=n || pread(fd,table,32*n,off)!=(int)(32*n)) _exit(92);
    void *live=(void*)getauxval(3); if (!live || memcmp(live,table,n*32)) _exit(93);
    write(2,"program headers agree\n",22);
}"""

PATH_LOADER = r"""
typedef unsigned U;
__asm__(".arm\n.global _start\n_start: mov r0,sp\n bl paths\n mov r7,#1\n svc #0");
__attribute__((visibility("hidden"))) U paths(U *sp) {
    U *p=sp+*sp+2, *ph=0, *dyn=0, n=0, base=0, idx=0, tag=0;
    while (*p++) {} for (;*p;p+=2) { if (*p==3) ph=(U*)p[1]; if (*p==5) n=p[1]; }
    if (!ph) return 221;
    for (U i=0;i<n;i++) { p=ph+8*i; if (*p==6) base=(U)ph-p[2]; }
    for (U i=0;i<n;i++) { p=ph+8*i; if (*p==2) dyn=(U*)(base+p[2]); }
    if (!dyn) return 222; unsigned char *s=0; U *syms=0,*hash=0;
    for (;*dyn;dyn+=2) { if (*dyn==5) s=(void*)(base+dyn[1]); if (*dyn==6) syms=(U*)(base+dyn[1]);
        if (*dyn==4) hash=(U*)(base+dyn[1]); if (*dyn==15||*dyn==29) {tag=*dyn;idx=dyn[1];} }
    if (!tag || !s) return 223;
    U watched=0; if (!hash || !syms) return 224;
    for (U i=0;i<hash[1];i++) { U *r=syms+4*i; unsigned char *name=s+r[0];
        if (r[2]==1 && name[0]=='w' && name[1]=='a' && name[2]=='t' && name[3]=='c' &&
            name[4]=='h' && name[5]=='e' && name[6]=='d' && name[7]==0) watched=*(unsigned char*)(base+r[1]); }
    for (s+=idx;*s;s++) tag=tag*3+*s; return 1+(tag+watched)%190;
}"""
