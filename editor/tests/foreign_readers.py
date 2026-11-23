"""Run check(editor, tempdir) with CLANG and LD_LLD, or find both on PATH.
QEMU_ARMEB enables the BE32 process controls. QEMU_I386 and I386_SYSROOT
(containing lib/ld-linux.so.2) enable the genuine i386 dynamic-linker probes.
"""
import os
from pathlib import Path
import shutil
import struct
import subprocess

from foreign_formats import observe


LOADER = """.syntax unified
.arm
.text
.global _start
_start:
 mov r2, sp
 ldr r0, [r2], #4
 add r2, r2, r0, lsl #2
 add r2, r2, #4
1:ldr r0, [r2], #4
 cmp r0, #0
 bne 1b
2:ldmia r2!, {r0,r1}
 cmp r0, #9
 bne 2b
 bx r1
"""
BE = """.syntax unified
.arm
.section .interp,"a",%progbits
.asciz "/ld-A"
.global watch
.type watch,%object
.set watch, .-BACK
.size watch, WIDTH
.text
.global _start
_start:
 ldr r1, =watch
 ldrb r0, [r1]
 mov r7, #1
 svc #0
"""
I386 = """extern unsigned char dep, wet;
extern unsigned char *const wet_address;
extern const unsigned char __ehdr_start[] __attribute__((visibility("hidden")));
unsigned char *unused(void) { return &wet; }
void _start(void) {
 const unsigned *p=(const unsigned *)(__ehdr_start+*(const unsigned *)(__ehdr_start+28));
 while (p[0]!=3) p+=8;
 unsigned unaligned; __builtin_memcpy(&unaligned,(const char *)p+14,sizeof unaligned);
 unsigned x=p[4], n;
 if (unaligned==(unsigned)wet_address) n=*wet_address;
 else n=x>65535 ? *(const unsigned char *)x : dep;
 __asm__ volatile ("int $0x80" :: "a"(1),"b"(n)); __builtin_unreachable();
}
"""


def tool(var, name):
    return os.environ.get(var) or shutil.which(name)


def check(editor, work):
    cc, ld = tool('CLANG','clang'), tool('LD_LLD','ld.lld')
    if not cc or not ld:
        print('Foreign object/relocation tests skipped: require Clang and LLD')
        return
    targets = subprocess.check_output([cc,'--print-targets'],text=True).split()
    d = work/'foreign-readers'
    d.mkdir()
    root = d/'sysroot'
    (root/'lib').mkdir(parents=True)
    def build(args):
        subprocess.run(args,cwd=d,check=True)
    def edit(src, new):
        dest = d/'edited'
        dest.write_bytes(b'sentinel')
        dest.chmod(0o755)
        r = subprocess.run([editor,'--set-interpreter',new,'--output',dest,src],capture_output=True)
        if r.returncode:
            assert r.stderr and not r.stdout and dest.read_bytes()==b'sentinel', r
            return None
        assert not r.stderr and not r.stdout
        assert subprocess.check_output([editor,'--print-interpreter',dest]) == new.encode()+b'\n'
        return dest
    def guest(qemu, file, expected):
        if qemu:
            r = subprocess.run([qemu,'-L',root,file],capture_output=True,env={'LC_ALL':'C'})
            assert (r.returncode,r.stdout,r.stderr)==(expected,b'',b''), (file,r)

    if 'armeb' in targets:
        q = tool('QEMU_ARMEB','qemu-armeb')
        if not q: print('BE32 raw tests enabled; guest omitted: missing qemu-armeb')
        (d/'loader.s').write_text(LOADER)
        assemble = [cc,'--target=armeb-linux-gnueabi','-march=armv5te','-c']
        build([*assemble,'loader.s','-o','loader.o'])
        build([ld,'-m','armelfb_linux_eabi','-shared','-e','_start','-o',root/'ld-A','loader.o'])
        shutil.copy2(root/'ld-A',root/'ld-B')
        sized = None
        for back, width, room in [(2,1,False),(3,1,False),(2,1,True),(3,1,True),(2,0,True)]:
            (d/'be.s').write_text(BE.replace('BACK',str(back)).replace('WIDTH',str(width)))
            build([*assemble,'be.s','-o','be.o'])
            src = d/'be'
            build([ld,'-m','armelfb_linux_eabi',*(['-z','separate-loadable-segments'] if room else []),
                   '-o',src,'be.o'])
            data = src.read_bytes()
            assert data[4:6]==b'\x01\x02' and data.count(b'/ld-A\0')==1
            if room and back==2:
                if width: sized = data
                else:
                    assert len(data)==len(sized) and [(x,y) for x,y in zip(sized,data) if x!=y]==[(1,0)]
            watched = data.index(b'/ld-A\0')+6-back
            guest(q,src,data[watched])
            unsafe = d/'in-place'
            unsafe.write_bytes(data.replace(b'/ld-A\0',b'/ld-B\0'))
            unsafe.chmod(0o755)
            guest(q,unsafe,unsafe.read_bytes()[watched])
            dest = edit(src,'/ld-B')
            if not dest:
                assert (back,width,room)==(2,1,False), (back,width,room)
                continue
            # Zero extent is an explicit boundary: the guest still reads that byte.
            actual = dest.read_bytes()[watched]
            if width: assert actual==data[watched], (back,room,actual)
            guest(q,dest,actual)
    else: print('BE32 source/raw/guest tests skipped: Clang has no armeb target')

    if 'x86' not in targets:
        print('i386 source/raw/guest tests skipped: Clang has no x86 target')
        return
    q = tool('QEMU_I386','qemu-i386')
    loader = Path(os.getenv('I386_SYSROOT','/usr/i686-linux-gnu'))/'lib/ld-linux.so.2'
    if q and loader.is_file():
        for dest in (root/'lib/ld-linux.so.2',root/'ldshort'):
            shutil.copy2(loader,dest)
    else:
        print('i386 raw tests enabled; glibc guest omitted: missing qemu-i386 or i386 ld-linux.so.2')
        q = None
    (d/'main.c').write_text(I386)
    (d/'provider.c').write_text('unsigned char dep=73, wet=51; unsigned char *const wet_address=&wet;\n')
    build([cc,'--target=i386-linux-gnu','-O2','-fPIC','-ffreestanding','-fno-stack-protector','-c','main.c','provider.c'])
    build([ld,'-m','elf_i386','-shared','-soname','libcase.so','-o','libcase.so','provider.o'])
    build([ld,'-m','elf_i386','-pie','-dynamic-linker','/lib/ld-linux.so.2','--no-as-needed',
           '-rpath','$ORIGIN','-o','original','main.o','libcase.so'])
    raw=(d/'original').read_bytes()
    read=lambda b,p: struct.unpack_from('<I',b,p)[0]
    put=lambda b,p,n: struct.pack_into('<I',b,p,n)
    assert raw[4:6]==b'\x01\x01'
    ph,sh=read(raw,28),read(raw,32)
    phs=[(ph+i*32,struct.unpack_from('<8I',raw,ph+i*32)) for i in range(struct.unpack_from('<H',raw,44)[0])]
    ss=[struct.unpack_from('<10I',raw,sh+i*40) for i in range(struct.unpack_from('<H',raw,48)[0])]
    interp,entry=next((at,p) for at,p in phs if p[0]==3)
    lead,p=next((at,p) for at,p in phs if p[0]==1 and p[1]==0)
    assert p[2]==0
    rel,= [s for s in ss if s[1]==9]
    syms=ss[rel[6]]
    names=ss[syms[6]]
    pool=raw[names[4]:names[4]+names[5]]
    def symbol(at):
        info=read(raw,at+4)
        assert info%256==6  # R_386_GLOB_DAT
        ix=read(raw,syms[4]+16*(info//256))
        return pool[ix:pool.index(0,ix)]
    wet,=[at for at in range(rel[4],rel[4]+rel[5],8) if symbol(at)==b'wet']
    def check_case(data, accepted, exitcode):
        src=d/'i386'
        src.write_bytes(data)
        src.chmod(0o755)
        guest(q,src,exitcode)
        dest=edit(src,'/ldshort')
        assert (dest is not None)==accepted
        if dest:
            observe(dest,'/ldshort')
            guest(q,dest,exitcode)
        return dest
    # After GLOB_DAT, a libc process can read wet through the active PHT at
    # either offset. The provider exports its pointer independently for the
    # unaligned comparison; preserving four bytes in a retired PHT loses this read.
    for field,accepted,exitcode in [(interp+16,False,51),(interp+14,False,51),(interp+12,True,73),
                                    (interp+28,True,73),(entry[1]+15,True,73)]:
        data=bytearray(raw)
        put(data,lead+24,p[6]|2)  # the dynamic linker legitimately writes this LOAD
        put(data,wet,field)
        dest=check_case(data,accepted,exitcode)
        if dest: assert dest.read_bytes()[field:field+4]==data[field:field+4]
    dep,=[at for at in range(rel[4],rel[4]+rel[5],8) if symbol(at)==b'dep']
    got=read(raw,dep)
    slot=next(p[1]+got-p[2] for _,p in phs if p[0]==1 and p[2]<=got and got+4<=p[2]+p[4])
    # A RELATIVE reads through a GOT pointer to the original PHT. Relocating
    # the active PHT can preserve this read. A four-byte write starting exactly
    # at the old table end is disjoint even though the original .interp starts there.
    end = ph+len(phs)*32
    assert end==entry[1]
    for adjacent in [False,True]:
        data=bytearray(raw)
        put(data,slot,interp+16)
        put(data,dep+4,8)
        if adjacent:
            put(data,lead+24,p[6]|2)
            put(data,wet,end)
        dest=check_case(data,True,entry[4])
        actual=dest.read_bytes()
        assert read(actual,28)!=ph and actual[interp+16:interp+20]==data[interp+16:interp+20]
    for relative in [False,True]:
        data=bytearray(raw)
        put(data,slot,entry[2]+16)  # original initializer points at '.' in the retired suffix
        if relative: put(data,dep+4,8)  # R_386_RELATIVE, symbol 0: B + A; GLOB_DAT uses S
        dest=check_case(data,True,ord('.') if relative else 73)
        if relative:
            damaged=bytearray(dest.read_bytes())
            damaged[entry[1]+16]=0
            (d/'damaged').write_bytes(damaged)
            (d/'damaged').chmod(0o755)
            guest(q,d/'damaged',0)
    # One late PT_LOAD shadows the DYNAMIC page, but its declared byte lies outside DYNAMIC.
    # A glibc RELATIVE from that page reads the old '.', while the nominal GLOB_DAT reads dep.
    dyn=next(s for _,s in phs if s[0]==2)
    stack=next(at for at,s in phs if s[0]==0x6474e551)
    page=4096
    va=dyn[2]//page*page
    assert dyn[1]+dyn[4]<page//2 and slot+4<page//2 and dyn[2]%page==dyn[1]
    new=(len(raw)+page-1)//page*page
    for shadow,relative in [(False,False),(True,False),(True,True)]:
        alias=bytearray(raw)+bytearray(new+page-len(raw))
        put(alias,slot,entry[2]+16)
        alias[new:new+page]=alias[:page]
        table=new+page//2
        alias[table:table+rel[5]]=alias[rel[4]:rel[4]+rel[5]]
        if relative: put(alias,table+dep-rel[4]+4,8)
        dt_rel,=[at for at in range(dyn[1],dyn[1]+dyn[4],8) if read(alias,at)==17]
        if relative: put(alias,new+dt_rel+4,va+page//2)
        final=page-16
        page_offset=new if shadow else 0
        struct.pack_into('<8I',alias,stack,1,page_offset+final,va+final,va+final,1,1,6,page)
        src=d/'shadow'
        src.write_bytes(alias)
        src.chmod(0o755)
        expected=ord('.') if relative else 73
        guest(q,src,expected)
        dest=edit(src,'/ldshort')
        if not shadow: assert dest, 'same effective file page is a valid source'
        if dest:
            if relative: assert dest.read_bytes()[entry[1]+16]==ord('.'), 'effective DT_REL lost its referent'
            guest(q,dest,expected)
