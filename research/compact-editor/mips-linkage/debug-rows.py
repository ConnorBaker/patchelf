"""Re-elect DEBUG's external cell, original raw byte and GNU NOTE after ordered insertion."""
import argparse
import gzip
import resource
import struct
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE, run

REL, DEBUG, MAIN, CELL, WATCH = 0x70000035, 21, 0x4005a0, 0x420010, 0x400298
WORD, HALF, PAIR = map(struct.Struct, ("<I", "<H", "<II"))
PAGES = (4096, 8192, 16384, 32768, 65536)


def word(data, off):
    return WORD.unpack_from(data, off)[0]


def directory(data, program):
    base, stride, count = (28, 42, 44) if program else (32, 46, 48)
    return [word(data, base) + i * HALF.unpack_from(data, stride)[0]
            for i in range(HALF.unpack_from(data, count)[0])]


def programs(data, kind):
    return [row for row in directory(data, True) if word(data, row) == kind]


def backing(data, addr, page):
    # Last page-mapped LOAD wins. Every address used below has a real file backing.
    rows = [p for p in programs(data, 1)
            if word(data,p+8)//page <= addr//page <= (word(data,p+8)+word(data,p+16)-1)//page]
    row = rows[-1]
    return (word(data,row+4)//page - word(data,row+8)//page)*page + addr


def dynamic(data):
    row, = programs(data, 2)
    pos, base, size = (word(data,row+i) for i in (4,8,16))
    named, = [s for s in directory(data,False) if word(data,s+4) == 6]
    assert (pos, base, size) == tuple(word(data,named+j) for j in (16,12,20))
    rows = list(PAIR.iter_unpack(data[pos:pos+size]))
    stop = next(i for i,(tag,_) in enumerate(rows) if tag == 0)
    return pos, base, rows[:stop], rows[stop:]


def notes(data):
    result = []
    for p in programs(data,4):
        pos, addr, size, mem = (word(data,p+i) for i in (4,8,16,20))
        nominal = data[pos:pos+size]
        for page in PAGES:
            off = backing(data,addr,page)
            assert data[off:off+mem] == nominal
        result.append(nominal)
    return result


def monitor(data, addr, pointer=False, enroll=False):
    data = bytearray(data)
    pos = backing(data,MAIN,4096)
    code = [0x3c080000 + (addr>>16), 0x35080000 + (addr&65535)]  # lui/ori t0, addr
    code += [0x8d080000,0x8d020000] if pointer else [0x91020000]  # lw t0, lw v0 or lbu v0
    for i, op in enumerate(code+[0x03e00008,0]):  # jr ra, nop
        WORD.pack_into(data,pos+4*i,op)
    if enroll:
        sections = directory(data,False)
        symtab, = [s for s in sections if word(data,s+4) == 2]
        sym = word(data,symtab+16)+45*16  # completed.0, one-byte STT_OBJECT
        assert data[sym+12] == 1 and word(data,sym+8) == 1
        WORD.pack_into(data,sym+4,addr)
        HALF.pack_into(data,sym+14,next(i for i,s in enumerate(sections) if word(data,s+4)==6))
    return data


def check(a,w):
    packet = HERE.parents[1]/'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    lib = w/'lib'
    lib.mkdir()
    def save(name,data):
        path = w/name
        path.write_bytes(data)
        path.chmod(0o755)
        return path
    for name in ('libfoo','libbar'):
        save('lib/'+name+'.so',gzip.decompress((packet/(name+'.gz')).read_bytes()))
    def guest(data,code):
        run(a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(lib),save('guest',data),rc=code)
    def edit(tool,source,args,ok=True):
        target = save('output',b'keep')
        run(tool,*args,'--output',target,save('input',source),rc=0 if ok else 1)
        if not ok:
            assert target.read_bytes()==b'keep'
        return target.read_bytes()
    source = bytearray(gzip.decompress((packet/'source.gz').read_bytes()))
    add = ['--add-debug-tag']
    assert edit(a.broader,source,add) == source
    pos, base, active, suffix = dynamic(source)
    i, = [i for i,r in enumerate(active) if r[0]==DEBUG]
    source[pos+i*8:pos+len(active)*8] = source[pos+(i+1)*8:pos+(len(active)+1)*8]
    pos, base, old, suffix = dynamic(source)
    assert all(k!=DEBUG for k,_ in old) and len(old)==27
    stop = base+len(old)*8
    dormant = source.copy()
    PAIR.pack_into(dormant,pos+len(old)*8+16,DEBUG,73)
    assert (DEBUG,73) in dynamic(dormant)[3]
    stop_subscriber = monitor(source,stop,enroll=True)
    for original in (source,dormant,monitor(source,WATCH,enroll=True),
                     stop_subscriber,monitor(source,stop+1,enroll=True)):
        edit(a.broader,original,add,False)
        if a.trial:
            denied = original == stop_subscriber
            data = edit(a.trial,original,add,not denied)
            if not denied:
                expected = bytearray(original)
                PAIR.pack_into(expected,pos+len(old)*8,DEBUG,0)
                assert data==expected
                guest(data,124 if original==monitor(source,WATCH,enroll=True) else
                      0 if original==monitor(source,stop+1,enroll=True) else 46)
                guest(monitor(data,CELL,pointer=True),1)
                guest(monitor(data,WATCH),124)
    # Order and relative target constrain different fields. Prepending the old raw
    # rows moves the target by eight. Correcting its operand still changes WATCH.
    for correct in (False,True):
        front = source.copy()
        shifted = [(k,(v-8) % 2**32 if correct and k==REL else v) for k,v in old]
        for i,(k,v) in enumerate([(DEBUG,0)]+shifted+suffix[:1]):
            PAIR.pack_into(front,pos+i*8,k,v)
        guest(front,46)
        guest(monitor(front,CELL,pointer=True),1 if correct else -11)
        guest(monitor(front,WATCH),16)
    # A compensating base shift keeps the row's address but consumes the last
    # eight original GNU ABI note bytes immediately preceding the table.
    back = source.copy()
    ph, = programs(back,2)
    sh, = [s for s in directory(back,False) if word(back,s+4)==6]
    for row,fields in ((ph,((4,-8),(8,-8),(12,-8),(16,8),(20,8))),
                       (sh,((12,-8),(16,-8),(20,8)))):
        for field, shift in fields:
            WORD.pack_into(back,row+field,word(back,row+field)+shift)
    PAIR.pack_into(back,pos-8,DEBUG,0)
    assert dynamic(back)[2] == [(DEBUG,0)]+old and notes(back)!=notes(source)
    guest(back,46)
    guest(monitor(back,CELL,pointer=True),1)
    guest(monitor(back,WATCH),124)
    for registered in (False,True):
        original = monitor(source,WATCH,enroll=True) if registered else source
        guest(original,124 if registered else 46)
        moved = bytearray(edit(a.upstream,original,add))
        _, newbase, rows, _ = dynamic(moved)
        assert [k for k,_ in rows] == [DEBUG]+[k for k,_ in old] and rows[0]==(DEBUG,0)
        for location, seq in ((base,old),(newbase,rows)):
            assert [(location+i*8+v) % 2**32 for i,(k,v) in enumerate(seq) if k==REL] == [CELL]
        origins = {backing(moved,WATCH,p) for p in PAGES}
        assert origins=={0x10298} and moved[0x10298]==0
        assert all(not (word(moved,r+16)<=0x10298<word(moved,r+16)+word(moved,r+20))
                   for r in directory(moved,False) if word(moved,r+4)!=8)
        guest(moved,0 if registered else 46)
        moved[origins.pop()] = 124
        # Rejoin the two contiguous GNU packets to preserve the original opaque PT_NOTE.
        p,q = programs(moved,4)
        assert b''.join(notes(moved))==notes(original)[0] and len(notes(original))==1
        n = word(moved,p+16)
        assert all(word(moved,p+j)+n==word(moved,q+j) for j in (4,8))
        n += word(moved,q+16)
        for j in (16,20):
            WORD.pack_into(moved,p+j,n)
        moved[q:q+32]=bytes(32)
        assert notes(moved)==notes(original)
        for name in ('.note.ABI-tag','.note.gnu.build-id','.MIPS.abiflags','.reginfo'):
            def named(data):
                sections = directory(data,False)
                names = word(data,sections[HALF.unpack_from(data,50)[0]]+16)
                row, = [r for r in sections if data[names+word(data,r):].split(b'\0',1)[0]==name.encode()]
                at = word(data,row+16)
                return data[at:at+word(data,row+20)]
            assert named(original)==named(moved)
        assert edit(a.upstream,moved,add)==moved
        for tool in (a.broader,a.upstream,a.selected):
            rename = ['--replace-needed','libfoo.so','libmoo.so']
            changed = edit(tool,moved,rename,tool!=a.selected)
            if tool==a.selected:
                continue
            assert run(tool,'--print-needed',save('after',changed))[0] == b'libmoo.so\nlibc.so.6\n'
            assert list(map(len,notes(changed))) == ([68] if tool==a.broader else [36,32])
            alias = lib/'libmoo.so'
            guest(changed,127)
            guest(monitor(changed,CELL,pointer=True),127)
            guest(monitor(changed,WATCH),127)
            alias.symlink_to('libfoo.so')
            guest(changed,(124 if tool==a.broader else 0) if registered else 46)
            guest(monitor(changed,CELL,pointer=True),1)
            guest(monitor(changed,WATCH),124 if tool==a.broader else 0)
            alias.unlink()
        for image in (original,moved):
            guest(image,124 if registered else 46)
            guest(monitor(image,CELL,pointer=True),1)
            guest(monitor(image,WATCH),124)
    print('Ordered DEBUG, original byte, r_debug, NOTE grouping and later three-editor rename verified.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for option in ('selected','broader','upstream','qemu','sysroot','trial'):
        parser.add_argument('--'+option,type=lambda p: Path(p).resolve(),required=option!='trial')
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix='elf-debug-rows-') as directory_name:
        check(parser.parse_args(),Path(directory_name))
