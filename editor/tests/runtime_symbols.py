"""Keep hash-selected exports and relocation-selected imports live when shrinking a path."""
import struct
import sys


def check(editor, work, library, sections, dynamic, run):
    old = work / 'old'
    src, dst = work / 'symbol-source.so', work / 'symbol-output.so'

    def publish(data, positive):
        src.write_bytes(data)
        assert run([work/'load', src]).stdout == '17\n'
        dst.write_bytes(b'previous output')
        run_edit = run([editor, '--shrink-rpath', '--output', dst, src], ok=False)
        assert src.read_bytes() == data
        if run_edit.returncode:
            assert not positive and run_edit.stderr and dst.read_bytes() == b'previous output', run_edit
        else:
            assert run([editor, '--print-rpath', dst]).stdout == f'{old}\n'
            assert run([work/'load', dst]).stdout == '17\n'

    runtime_dynsym(editor, work, sections, run)
    overlay_pages(editor, work, library, dynamic, run)
    pool_observers(editor, work, library, sections, dynamic, run)
    for style in ('gnu', 'sysv', 'both'):
        for symbol in ('observe', 'package_value'):
            library(src, 'extern int package_value(void); int observe(void){return package_value();}',
                    f'-Wl,--hash-style={style}', '-Wl,-soname,libguest.so',
                    f'-Wl,-rpath,{old}:{work}/unused/{symbol}', '-Wl,--enable-new-dtags,--no-as-needed',
                    f'-L{old}', '-lfirst')
            data = bytearray(src.read_bytes())
            shoff, width, ss = sections(data)
            (ti, tab), = [(i, s) for i,s in enumerate(ss) if s[1] == 11]
            pool, words, _ = dynamic(data)
            assert (4 in words, 0x6ffffef5 in words) == (style != 'gnu', style != 'sysv')
            syms, size, stride = tab[4], tab[5], tab[9]
            assert stride == 24 and size % stride == 0
            operand = lambda tag: struct.unpack_from('<Q', data, words[tag][0])[0]
            name = symbol.encode()
            ordinal, = [i for i in range(size // stride)
                        if pool[struct.unpack_from('<I',data,syms+i*stride)[0]:].split(b'\0',1)[0] == name]
            path = operand(29)
            last = pool.index(0,path) - len(name)
            assert pool[last:last+len(name)] == name
            struct.pack_into('<I', data, syms+ordinal*stride, last)
            publish(data, True)
            short = data.copy()
            struct.pack_into('<Q',short,shoff+ti*width+32,ordinal*stride)
            publish(short, False)
            if symbol != 'package_value':
                continue

            # Leave SHT and both hash counts intact. Only the actual JUMP_SLOT
            # selects the extra, backed import beyond the declared symbol table.
            phoff, = struct.unpack_from('<Q',data,32)
            kind, _, offset, va, _, length, memory = struct.unpack_from('<IIQQQQQ',data,phoff)
            assert (kind, offset, va, length) == (1,0,0,memory)
            pos = (length + 7) & ~7
            end = pos + size + stride
            assert end < min(s[4] for s in ss if s[4] >= length) and not any(data[length:end])
            struct.pack_into('<QQ',data,phoff+32,end,end)
            struct.pack_into('<QQ',data,shoff+ti*width+16,pos,pos)
            struct.pack_into('<Q',data,words[6][0],pos)
            data[pos:pos+size] = data[syms:syms+size]
            data[pos+size:end] = data[syms+ordinal*stride:syms+(ordinal+1)*stride]
            struct.pack_into('<I',data,pos+ordinal*stride,0)
            rela = operand(23)
            info, = struct.unpack_from('<Q',data,rela+8)
            assert operand(20) == 7 and operand(2) == 24 and info >> 32 == ordinal
            struct.pack_into('<Q',data,rela+8,((size//stride)<<32) | (info & 0xffffffff))
            publish(data, False)

def overlay_pages(editor, work, library, dynamic, run):
    """A one-byte later LOAD replaces the page containing the proposed pool."""
    src, dst = work/'overlay-source', work/'overlay-output'
    library(src, '__asm__(".text\\n.space 8192,0\\n"); extern int package_value(void); '
            'int observe(void){return package_value();}', '-Wl,--hash-style=gnu',
            '-Wl,-rpath,$ORIGIN/old:$ORIGIN/new', '-Wl,--no-as-needed', f'-L{work}/old', '-lfirst')
    original = src.read_bytes()
    base, = struct.unpack_from('<Q', original,32)
    count, = struct.unpack_from('<H', original,56)
    ph = [struct.unpack_from('<II6Q',original,base+56*i) for i in range(count)]
    (rx_id,rx),(rw_id,rw) = [(i,p) for i,p in enumerate(ph) if p[0]==1]
    stack = next(i for i,p in enumerate(ph) if p[0]==0x6474e551)
    pool, _, _ = dynamic(original)
    name = 'libreplacement-long.so'
    end = rx[2]+rx[5]
    marker = (end+len(pool)+len(name)+32)//16*16
    page = marker//4096*4096
    va = rx[3]+marker-rx[2]
    assert rx_id+1==rw_id<=stack and va<rw[3] and page==(end-1)//4096*4096 and page>0
    for clone in (False,True):
        data = bytearray(original)
        offset = marker
        if clone:
            offset = (len(data)+65535)//65536*65536+marker%65536
            data.extend(bytes(offset//4096*4096-len(data))+original[page:page+4096])
        data[base+56*(rw_id+1):base+56*(stack+1)] = original[base+56*rw_id:base+56*stack]
        struct.pack_into('<II6Q',data,base+56*rw_id,1,rx[1],offset,va,va,1,1,65536)
        src.write_bytes(data)
        assert run([work/'load',src]).stdout=='17\n'
        run([editor,'--replace-needed','libfirst.so',name,'--output',dst,src])
        assert src.read_bytes()==data and run([work/'load',dst]).stdout=='29\n'


def pool_observers(editor, work, library, sections, dynamic, run):
    """A declared object can read a changing LOAD field or the pool through another page mapping."""
    src, dst = work/'pool-watch-source', work/'pool-watch-output'
    library(src, 'unsigned char watch; static int x=44; void *held=&x; int observe(void){return 42;}',
            '-Wl,-soname,libcandidate.so', '-Wl,-rpath,/old')
    original = src.read_bytes()
    phoff, = struct.unpack_from('<Q', original, 32)
    phnum, = struct.unpack_from('<H', original, 56)
    progs = [(off,struct.unpack_from('<II6Q', original, off)) for off in range(phoff,phoff+56*phnum,56)]
    hdr, first = next((off,p) for off,p in progs if p[0] == 1 and p[2] == 0)
    _, _, ss = sections(original)
    symbol = {}
    for s in ss:
        if s[1] in (2, 11):
            for pos in range(s[4],s[4]+s[5],s[9]):
                idx = ss[s[6]][4] + struct.unpack_from('<I',original,pos)[0]
                name = original[idx:original.index(0,idx)]
                symbol.setdefault(name, []).append(pos)
    sample = 'import ctypes as c,sys;print(c.c_ubyte.in_dll(c.CDLL(sys.argv[1]),"watch").value)'
    needed = '/a/longer/relocated/provider'
    def origin(b):
        return struct.unpack_from('<Q', b, dynamic(b)[2]+24)[0]
    run([editor, '--set-rpath', needed, '--output', dst, src])
    normal = origin(dst.read_bytes())
    assert first[3] == 0 and normal == first[5], 'the ordinary fixture must use its first LOAD tail'
    for case in ('size', 'same-lane', 'both', 'same-page', 'other-page'):
        b = bytearray(original)
        field = hdr+32+(7 if case=='same-lane' else 0)
        if case in ('same-page','other-page'):
            stack = next(off for off,p in progs if p[0] == 0x6474e551)
            va = ((max(p[3]+p[6] for _,p in progs)+65535)//65536 + 1)*65536
            base = 0 if case=='same-page' else (len(b)+65535)//65536*65536
            if base:
                b.extend(bytes(base-len(b))+bytes([77])*65536)
            struct.pack_into('<II6Q', b, stack, 1, 4, base+1, va+1, va+1, 1, 1, 65536)
            field = va+normal+1
        for pos in symbol[b'watch']:
            struct.pack_into('<Q', b, pos+8, field)
        if case=='both':
            for pos in symbol[b'x']:
                struct.pack_into('<Q', b, pos+8, 32)
        src.write_bytes(b)
        before = run([sys.executable,'-c',sample,src]).stdout
        dst.write_bytes(b'previous')
        edit = run([editor,'--set-rpath',needed,'--output',dst,src],ok=False)
        assert src.read_bytes() == b
        if case=='both':
            assert edit.returncode and dst.read_bytes()==b'previous' and 'observed storage' in edit.stderr
        else:
            assert not edit.returncode and run([sys.executable,'-c',sample,dst]).stdout == before, (case,edit)
            assert (origin(dst.read_bytes()) == normal) == (case in ('same-lane','other-page'))


def runtime_dynsym(editor, work, sections, run):
    """An exported object uses the loaded DT_SYMTAB even when no relocations exist."""
    src, out = work/'symbol-pie', work/'edited-symbol-pie'
    original, short = work/'original-ld.so.2', work/'ld'
    loader = run([editor, '--print-interpreter', sys.executable]).stdout.rstrip()
    for name in (original, short):
        name.symlink_to(loader)
    run(['cc','-fPIE','-ffreestanding','-fno-asynchronous-unwind-tables','-c','-x','c','-','-o',work/'sym.o'],
        data='unsigned char watched=77; void _start(void){__builtin_trap();}')
    run(['ld.bfd','-pie','-E','--hash-style=gnu','-z','max-page-size=65536','--section-start=.dynsym=0x150000',
         '--dynamic-linker',original,'-o',src,work/'sym.o'])
    inspector = work/'inspect-symbol.so'
    run(['cc','-shared','-fPIC','-x','c','-','-o',inspector,'-ldl'], data=
        '#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <unistd.h>\n'
        '__attribute__((constructor)) static void watch(void){ unsigned char *s=dlsym(RTLD_DEFAULT,"watched"); _exit(s?*s:222);}')
    guest = lambda file: run([file],env={'LD_PRELOAD':str(inspector)},ok=False).returncode
    assert guest(src)==77
    data = src.read_bytes()
    shoff, shent, ss = sections(data)
    assert not any(s[1] in (4,9,19) and s[5] for s in ss)
    syms, = [s for s in ss if s[1]==11]
    pos, = [i for i in range(syms[4],syms[4]+syms[5],syms[9])
            if data.startswith(b'watched\0',ss[syms[6]][4]+struct.unpack_from('<I',data,i)[0])]
    start, = struct.unpack_from('<Q',data,32)
    count, = struct.unpack_from('<H',data,56)
    ph = [struct.unpack_from('<II6Q',data,start+i*56) for i in range(count)]
    interp, = [p for p in ph if p[0]==3]
    load, = [p for p in ph if p[0]==1 and p[3]<=syms[3]<p[3]+p[5]]
    assert load[2]%65536==load[3]%65536==0 and load[5]<0xff0
    spare = next(i for i,p in enumerate(ph) if p[0]==0x6474e552)
    insert = ph.index(load)+1
    for shadow in (False,True):
        b = bytearray(data)
        active = load[2]
        if shadow:
            active = (len(data)+65535)//65536*65536
            b.extend(bytes(active-len(b))+data[load[2]:load[2]+65536].ljust(65536,b'\0'))
        b[start+56*(insert+1):start+56*(spare+1)] = data[start+56*insert:start+56*spare]
        struct.pack_into('<II6Q',b,start+56*insert,1,load[1],active+0xff0,load[3]+0xff0,load[3]+0xff0,1,1,65536)
        struct.pack_into('<Q',b,active+pos-load[2]+8,interp[3]+interp[5]-4)
        src.write_bytes(b)
        assert guest(src)==ord('o')
        out.write_bytes(b'sentinel'); out.chmod(0o755)
        result = run([editor,'--set-interpreter',short,'--output',out,src],ok=False)
        if shadow:
            assert result.returncode and out.read_bytes()==b'sentinel', result
        else:
            assert not result.returncode and guest(out)==ord('o'), result

    # glibc skips a map whose selected hash has zero buckets. Its independent
    # DT pointer can survive removal of the GNU_HASH section declaration.
    i, h = next((i,h) for i,h in enumerate(ss) if h[1]==0x6ffffff6)
    for empty in (False,True):
        b = bytearray(data)
        struct.pack_into('<I',b,shoff+i*shent+4,1)
        if empty:
            struct.pack_into('<I',b,h[4],0)
        src.write_bytes(b)
        assert guest(src)==(222 if empty else 77)
        out.write_bytes(b'sentinel')
        result = run([editor,'--set-interpreter',short,'--output',out,src],ok=False)
        if empty:
            assert not result.returncode and guest(out)==222, result
        else:
            assert result.returncode and out.read_bytes()==b'sentinel', result
