"""Read FLAGS_1 from the emitted program table on all four GNU ELF formats."""
from sys import byteorder
from foreign_formats import geometry

FLAGS1, NODEFLIB = 0x6ffffffb, 2048


def words(data):
    order, wide, _, headers = geometry(data)
    endian, width = ('big' if order == '>' else 'little'), (8 if wide else 4)
    _, off, _, _, size, _, _ = next(h for h in headers if h[0] == 2)
    rows = []
    for pos in range(off, off+size, 2*width):
        tag, value = (int.from_bytes(data[i:i+width], endian) for i in (pos, pos+width))
        rows.append((tag, value, pos))
        if not tag:
            return rows, width, endian
    raise ValueError('unterminated DYNAMIC')


def check(reference, compact, work, run):
    for original in sorted((work/'four-formats').glob('*/target.so')):
        data = original.read_bytes()
        rows, width, endian = words(data)
        assert not any(t == FLAGS1 for t, _, _ in rows)
        pos = next(p for t, _, p in rows if t == 14)
        encode = lambda n: n.to_bytes(width, endian)
        for existing in (False, True):
            source = original.with_name('source-flags.so')
            source.write_bytes(data[:pos]+encode(FLAGS1)+encode(0x21)+data[pos+2*width:] if existing else data)
            for tool in (reference, compact):
                out = original.with_name('enabled.so')
                run([tool,'--no-default-lib','--output',out,source])
                actual, _, _ = words(out.read_bytes())
                bit = NODEFLIB if tool == compact else int.from_bytes(NODEFLIB.to_bytes(width,byteorder),endian)
                expected = [(FLAGS1,0x21|bit) if existing and p == pos else (t,v) for t,v,p in rows]
                if not existing:
                    expected.insert(0,(FLAGS1,bit))
                assert [t for t,_,_ in actual] == [t for t,_ in expected]
                assert [v for t,v,_ in actual if t == FLAGS1] == [v for t,v in expected if t == FLAGS1]
                if tool == compact:
                    assert [(t,v) for t,v,_ in actual] == expected
                if tool == compact and existing:
                    assert out.read_bytes() == source.read_bytes()[:pos+width]+encode(0x21|bit)+data[pos+2*width:]
