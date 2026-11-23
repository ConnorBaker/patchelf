"""Keep hash-selected exports and relocation-selected imports live when shrinking a path."""
import struct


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

    overlay_pages(editor, work, library, dynamic, run)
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
