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
