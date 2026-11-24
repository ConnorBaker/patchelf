"""Exercise the glibc main program's write to the effective DT_DEBUG value."""
import platform
import resource
import signal
import struct
import subprocess
import sys


GUEST = r'''
#include <elf.h>
#if defined(__aarch64__)
__asm__(".global _start\n_start: mov x0,sp\nbl probe\nmov x8,93\nsvc 0");
#elif defined(__x86_64__)
__asm__(".global _start\n_start: mov %rsp,%rdi\ncall probe\nmov %eax,%edi\nmov $60,%eax\nsyscall");
#endif
#ifdef FIXED
extern const volatile unsigned long watch __attribute__((visibility("hidden")));
int probe(unsigned long *sp) {
    unsigned long v=watch;
    return v==0x5a5a5a5a5a5a5a5aUL ? 62 : 60 + (v!=0);
}
#else
int probe(unsigned long *sp) {
    sp += *sp + 2;
    while (*sp++) {}
    Elf64_Phdr *ph = 0;
    unsigned long count = 0, origin = 0, dynamic = 0;
    for (Elf64_auxv_t *a = (void *)sp; a->a_type; ++a) {
        if (a->a_type == AT_PHDR) ph = (void *)a->a_un.a_val;
        if (a->a_type == AT_PHNUM) count = a->a_un.a_val;
    }
    for (unsigned long i = 0; i < count; ++i) {
        if (ph[i].p_type == PT_PHDR) origin = ph[i].p_vaddr;
        if (ph[i].p_type == PT_DYNAMIC) dynamic = ph[i].p_vaddr;
    }
    for (Elf64_Dyn *d = (void *)((unsigned long)ph-origin+dynamic); d->d_tag; ++d)
        if (d->d_tag == DT_DEBUG) return 41 + (d->d_un.d_ptr != 0);
    return 40;
}
#endif
'''


def check(reference, compact, work, run):
    if (sys.platform != 'linux' or platform.libc_ver()[0] != 'glibc'
            or platform.machine() not in ('aarch64','x86_64') or sys.byteorder != 'little'):
        print('DT_DEBUG startup control skipped: requires native AArch64 or x86-64 Linux glibc')
        return
    case = work/'debug-permissions'
    case.mkdir()
    main = case/'main'
    def link(*extra):
        run(['cc','-nostdlib','-fPIE','-fno-stack-protector','-fuse-ld=bfd','-pie','-Wl,-z,norelro',
             '-Wl,--spare-dynamic-tags=6',*extra,'-x','c','-','-o',main],data=GUEST)
        return main.read_bytes()
    def directory(raw):
        ph, = struct.unpack_from('<Q',raw,32)
        width,count = struct.unpack_from('<HH',raw,54)
        rows = [(i,struct.unpack_from('<II6Q',raw,i)) for i in range(ph,ph+width*count,width)]
        dt,dyn = next((i,p) for i,p in rows if p[0]==2)
        load, = [i for i,p in rows if p[0]==1 and p[3]<=dyn[3] and dyn[3]+dyn[5]<=p[3]+p[5]]
        pairs = list(struct.iter_unpack('<QQ',raw[dyn[2]:dyn[2]+dyn[5]]))
        stop = next(i for i,(tag,_) in enumerate(pairs) if tag==0)
        return dt,dyn,load,[pair for pair in pairs[:stop] if pair[0]!=21]
    raw = link()
    dt,dyn,load,active = directory(raw)
    def outcome(path):
        r = subprocess.run([path],cwd=case,capture_output=True,env={'LC_ALL':'C'},
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
        assert not r.stdout and not r.stderr, r
        return r.returncode
    for dw,lw in [(0,0),(0,1),(1,1),(1,0)]:
        src = case/f'main-{dw}-{lw}'
        body = bytearray(raw)
        for pos,writable in [(dt,dw),(load,lw)]:
            flags, = struct.unpack_from('<I',body,pos+4)
            struct.pack_into('<I',body,pos+4,(flags & ~2)|2*writable)
        for i,pair in enumerate(active+[(0,0),(0,0)]):
            struct.pack_into('<QQ',body,dyn[2]+16*i,*pair)
        src.write_bytes(body)
        src.chmod(0o755)
        signal_fault = -signal.SIGSEGV
        assert outcome(src)==(signal_fault if dw and not lw else 40)
        hand = case/'add-one-field'
        body[dyn[2]+16*len(active)] = 21
        hand.write_bytes(body)
        hand.chmod(0o755)
        assert outcome(hand)==(42 if lw else signal_fault)
        for name,tool in [('upstream',reference),('compact',compact)]:
            out = case/name
            out.write_bytes(b'sentinel')
            out.chmod(0o755)
            edit = run([tool,'--add-debug-tag','--output',out,src],ok=False)
            assert not edit.stdout and bool(edit.stderr)==bool(edit.returncode), edit
            if edit.returncode:
                assert name=='compact' and not (dw and lw) and out.read_bytes()==b'sentinel', edit
            else:
                assert outcome(out)==42, (name,dw,lw)

    # The fixed address is selected by the GNU linker in the ORIGINAL table. Each main
    # reads precisely its linked word even when the editor moves the active DEBUG row.
    def watched(offset):
        return link('-DFIXED','-Wl,--export-dynamic',f'-Wl,--defsym,watch=_DYNAMIC+{offset}')
    _,_,_,active = directory(watched(0))
    old_slot = (len(active)+1)*16 + 8
    for step in (0,1,3):
        offset = old_slot+step*16
        body = bytearray(watched(offset))
        _,dyn,_,active = directory(body)
        row = dyn[2]
        words = active+[(16,0),(21,0),(0,0)]  # ignored SYMBOLIC value and following NULL both equal zero
        assert len(words)*16+32 <= dyn[5]
        for i,pair in enumerate(words+[(0,0),(0,0)]): struct.pack_into('<QQ',body,row+16*i,*pair)
        sh, = struct.unpack_from('<Q',body,40)
        width,count = struct.unpack_from('<HH',body,58)
        ss = [struct.unpack_from('<II4QII2Q',body,sh+i*width) for i in range(count)]
        di, = [i for i,s in enumerate(ss) if s[1]==6]
        names = ss[ss[di][6]]
        probe = body[names[4]:names[4]+names[5]].index(b'probe\0')
        # --defsym emits an ABS alias. Enroll that exact compiled address as a sized
        # section-owned STT_OBJECT. The instruction stream and the alias value stay fixed.
        found = False
        for sym in [s for s in ss if s[1] in (2,11)]:
            names = ss[sym[6]][4]
            for pos in range(sym[4],sym[4]+sym[5],24):
                ix, = struct.unpack_from('<I',body,pos)
                if not body.startswith(b'watch\0',names+ix): continue
                assert struct.unpack_from('<Q',body,pos+8)[0]==dyn[3]+offset
                body[pos+4] = (body[pos+4] & 0xf0) | 1
                struct.pack_into('<H',body,pos+6,di)
                struct.pack_into('<Q',body,pos+16,8)
                found = True
        assert found
        src = case/f'watch-{step}'
        src.write_bytes(body)
        src.chmod(0o755)
        expected = 61 if step==0 else 60
        assert outcome(src)==expected
        hand = case/'prepend'
        body[row:row+16*(len(words)+1)] = struct.pack('<QQ',29,probe)+body[row:row+16*len(words)]
        assert body[row+offset:row+offset+8] == src.read_bytes()[row+offset:row+offset+8] == bytes(8)
        hand.write_bytes(body)
        hand.chmod(0o755)
        assert outcome(hand)==(61 if step==1 else 60)
        for name,tool in [('upstream',reference),('compact',compact)]:
            out = case/f'{name}-watch-{step}'
            out.write_bytes(b'sentinel')
            out.chmod(0o755)
            edit = run([tool,'--set-rpath','probe','--output',out,src],ok=False)
            if edit.returncode:
                assert name=='compact' and step==1 and edit.stderr and out.read_bytes()==b'sentinel', edit
            else:
                assert run([tool,'--print-rpath',out]).stdout=='probe\n'
                actual = outcome(out)
                assert actual==expected if name=='compact' else actual in (60,61,62)

        # The two files can store exactly the same zero at watch while glibc's
        # chosen DEBUG operand moves onto or off that fixed address.
        for label, suffix in [
            ('moving', [(29,probe),(16,0),(21,0)]),
            ('duplicate', [(29,probe),(21,0),(21,0)]),
            ('stationary', [(16,0),(21,0),(29,probe)]),
        ]:
            if label == "stationary" and step == 1:
                continue  # This occurrence owns the nonzero RUNPATH operand itself.
            data = bytearray(src.read_bytes())
            # A nonzero terminal would itself change the initialized watched
            # word in the moving-away case. Check that residual separately.
            residual = 0x5a5a if step == 3 else 0
            full = active + suffix + [(0,residual)]
            data[row:row+16*len(full)] = b''.join(struct.pack('<QQ',*r) for r in full)
            before, after = case/'remove-input',case/'remove-output'
            before.write_bytes(data)
            before.chmod(0o755)
            active_watch = 0 if label == 'stationary' else 1
            assert outcome(before) == 60 + (step == active_watch), (label,step,outcome(before),active_watch)
            after.write_bytes(b'sentinel')
            after.chmod(0o755)
            edit = run([compact,'--remove-rpath','--output',after,before],ok=False)
            if step < 2 and label != 'stationary':
                assert edit.returncode and after.read_bytes() == b'sentinel', edit
            else:
                assert edit.returncode == 0 and outcome(after) == outcome(before), edit
                kept = [pair for pair in full if pair[0]!=29]
                assert after.read_bytes()[row:row+16*len(kept)] == b''.join(struct.pack('<QQ',*r) for r in kept)

    if platform.machine()=='aarch64':
        from debug_move import check as first_debug
        first_debug(reference,compact,case,run)
