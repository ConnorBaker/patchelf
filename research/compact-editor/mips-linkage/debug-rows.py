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
    def guest(data,code,eager=False):
        binding = ['-E','LD_BIND_NOW=1'] if eager else []
        run(a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(lib),*binding,save('guest',data),rc=code)
    def edit(tool,source,args,ok=True):
        target = save('output',b'keep')
        run(tool,*args,'--output',target,save('input',source),rc=0 if ok else 1)
        if not ok:
            assert target.read_bytes()==b'keep'
        return target.read_bytes()
    def following(moved,registered,upstream_byte,tail=False):
        use_public = tail and a.public_tail
        broader = a.public_tail if use_public and a.public_family=='broader' else a.broader
        selected = a.public_tail if use_public and a.public_family=='selected' else a.selected
        for tool in (broader,a.upstream,selected):
            rename = ['--replace-needed','libfoo.so','libmoo.so']
            changed = edit(tool,moved,rename,tool!=selected)
            if tool==selected:
                continue
            assert run(tool,'--print-needed',save('after',changed))[0] == b'libmoo.so\nlibc.so.6\n'
            assert list(map(len,notes(changed))) == ([68] if tool==broader else [36,32])
            alias = lib/'libmoo.so'
            guest(changed,127)
            guest(monitor(changed,CELL,pointer=True),127)
            guest(monitor(changed,WATCH),127)
            alias.symlink_to('libfoo.so')
            guest(changed,(124 if tool==broader else upstream_byte) if registered else 46)
            guest(monitor(changed,CELL,pointer=True),1)
            guest(monitor(changed,WATCH),124 if tool==broader else upstream_byte)
            if tail:
                if tool==broader:
                    assert owned(changed,6)[:2]==owned(moved,6)[:2]
                    assert owned(changed,53)[:2]==owned(moved,53)[:2]
                    if registered:
                        assert owned(changed,45)[:2]==(WATCH,0xfff1)
                abi = monitor(changed,0x400214)  # A byte inside the original __abi_tag.
                guest(abi,2 if tool==broader else 167,True)
            alias.unlink()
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
        following(moved,registered,0)
        for image in (original,moved):
            guest(image,124 if registered else 46)
            guest(monitor(image,CELL,pointer=True),1)
            guest(monitor(image,WATCH),124)
    if a.tail_lean or a.public_tail:
        def trial(original,error=None):
            if a.public_tail:
                return edit(a.public_tail,original,add,not error)
            target = save('trial',b'keep')
            _, err = run('env','LEAN_PATH='+str(a.tail_editor_root/'.lake/build/lib/lean'),
                         a.tail_lean,'--run',HERE/'DynamicTail.lean',save('input',original),target,
                         rc=1 if error else 0)
            if error:
                assert error in err and target.read_bytes()==b'keep'
            return target.read_bytes()
        def owned(data,symbol):
            tab, = [s for s in directory(data,False) if word(data,s+4)==2]
            at = word(data,tab+16)+symbol*16
            return word(data,at+4), HALF.unpack_from(data,at+14)[0], at
        section_owned = monitor(source,WATCH,enroll=True)
        _,_,sym = owned(section_owned,45)
        assert owned(section_owned,45)[:2]==(WATCH,6)
        guest(section_owned,124)
        trial(section_owned,b'additional symbol belongs to the moved section')
        absolute = section_owned.copy()
        HALF.pack_into(absolute,sym+14,0xfff1)
        guest(absolute,124)
        for original,registered in ((source,False),(absolute,True),(dormant,False)):
            moved = trial(original)
            newpos, newva, newrows, newtail = dynamic(moved)
            _, _, previous, oldtail = dynamic(original)
            if a.public_tail:
                target = w/'with-print'
                assert run(a.public_tail,'--print-needed',*add,'--output',target,save('input',original))[0] == b'libfoo.so\nlibc.so.6\n'
                assert target.read_bytes()==moved
            if a.tail_lean:
                assert (newpos,newva,len(moved)) == (0x7d8,0x4007d8,len(original))
            target = base+15*8+previous[15][1]
            assert previous[15]==(REL,0x1fd7c) and newrows[16][0]==REL
            assert target==newva+16*8+newrows[16][1]==CELL
            assert newrows == [(DEBUG,0)]+previous[:15]+[newrows[16]]+previous[16:] and newtail==oldtail
            assert notes(moved)==notes(original) and moved[pos:pos+272]==original[pos:pos+272]
            for sym in (6,53):  # The static section symbol and named _DYNAMIC object.
                assert owned(original,sym)[:2]==(base,6) and owned(moved,sym)[:2]==(newva,6)
            if registered:
                assert owned(moved,45)[:2]==(WATCH,0xfff1) and WATCH < newva
            for page in PAGES:
                start = backing(moved,0x4001fc,page)
                assert moved[start:start+32] == original[0x1fc:0x21c]
            for eager in (False,True):
                for data,code in ((moved,124 if registered else 46),(monitor(moved,CELL,True),1),
                                  (monitor(moved,WATCH),124),(monitor(moved,0x400214),2)):
                    guest(data,code,eager)
            assert edit(a.public_tail or a.broader,moved,add)==moved and edit(a.upstream,moved,add)==moved
            if original!=dormant:
                following(moved,registered,19,True)
        # A live subscriber to the proposed file-backed RX page distinguishes a
        # geometry offer from a grant. Adjacent unmodified padding may be shared.
        for delta in (0,1):
            addr = 0x4007d8+delta
            original = monitor(source,addr,enroll=True)
            _,_,sym = owned(original,45)
            HALF.pack_into(original,sym+14,0xfff1)  # fixed absolute address in the page
            guest(original,0)
            out = trial(original,None if delta else b'original subscriber changes')
            if delta:
                guest(out,0)
        if a.public_tail:
            # A canonical symbol with an absolute binding can label the active
            # root. An unrelated absolute word at that address is independent.
            _,_,root = owned(source,53)
            label = source.copy()
            HALF.pack_into(label,root+14,0xfff1)
            stale = a.absolute_debug_root=='stale'
            out = trial(label)
            _,published,_,_ = dynamic(out)
            expect_label = base if stale else published
            assert owned(out,53)[:2]==(expect_label,0xfff1)
            for wordpos,value in ((root+4,base+4),(root,word(source,owned(source,38)[2]))):
                other = label.copy()
                WORD.pack_into(other,wordpos,value)
                result = trial(other)
                assert word(result,root+4)==word(other,root+4)
            weak = label.copy()
            weak[root+12] = 0x21
            trial(weak,None if stale else b'unsupported canonical label')
            for neighbor in (False,True):
                # Map .symtab read-only so the program can observe st_value
                # separately from the byte observed through that symbol.
                file_at = root+4+(2 if neighbor else 0)
                mapped = monitor(label,0x3000000+file_at-0x10000,enroll=True)
                HALF.pack_into(mapped,sym+14,0xfff1)
                extra, = programs(mapped,0)
                extent = len(mapped)-0x10000
                struct.pack_into('<8I',mapped,extra,1,0x10000,0x3000000,0x3000000,extent,extent,4,0x10000)
                guest(mapped,mapped[file_at])
                result = trial(mapped,None if neighbor or stale else b'subscribed label word')
                if neighbor or stale:
                    guest(result,mapped[file_at])
            # The operation carries the stopped raw tape, even if the program
            # separately reads its unused second word or a dormant row follows.
            stopped = source.copy()
            PAIR.pack_into(stopped,pos+len(old)*8,0,73)
            PAIR.pack_into(stopped,pos+(len(old)+1)*8,DEBUG,211)
            stop_monitor = monitor(stopped,stop+4,enroll=True)
            HALF.pack_into(stop_monitor,sym+14,0xfff1)
            guest(stop_monitor,73)
            result = trial(stop_monitor)
            assert dynamic(result)[3]==dynamic(stopped)[3]
            guest(result,73)
            ph, = programs(source,2)
            rx = programs(source,1)[0]
            def physical(data,base):
                return word(data,base+12)
            for delta in (None,0x100000):
                original = source.copy()
                for header in ((ph,) if delta is None else (ph,rx)):
                    value = 0 if delta is None else physical(original,header)+delta
                    WORD.pack_into(original,header+12,value)
                out = trial(original)
                _, va, _, _ = dynamic(out)
                assert physical(out,programs(out,2)[0]) == (0 if delta is None else va+delta)
                guest(out,46)
            # An exclusive interval endpoint of 2^32 is valid. Only the
            # neighboring placement makes a represented physical byte wrap.
            new = trial(source)
            published_rx = programs(new,1)[0]
            length = word(new,published_rx+16)
            for extra in (0,1):
                original = source.copy()
                load_base = (1<<32)-length+extra
                WORD.pack_into(original,rx+12,load_base)
                WORD.pack_into(original,ph+12,load_base+base-word(source,rx+8))
                guest(original,46)
                result = trial(original,b'physical extent overflow' if extra and not stale else None)
                if not extra or stale:
                    load = programs(result,1)[0]
                    assert word(result,load+12)+word(result,load+16)==(1<<32)+extra
                    guest(result,46)
            # The absolute file-offset subscriber distinguishes the changed byte
            # of the PT_DYNAMIC row from its unchanged most significant byte.
            addr = 0x400000+ph+4
            for delta in (0,3):
                original = monitor(source,addr+delta,enroll=True)
                HALF.pack_into(original,sym+14,0xfff1)
                guest(original,source[ph+4+delta])
                out = trial(original,None if delta else b'held original PHT field')
                if delta:
                    guest(out,source[ph+4+delta])
            unregistered = monitor(source,0x4007d8)
            guest(unregistered,0)
            out = trial(unregistered)
            byte = out[backing(out,0x4007d8,4096)]
            guest(out,byte)
            print('Unregistered guest read at the original RX tail:',0,'->',byte)
            if a.cross_strip:
                stripped = w/'stripped'
                run(a.cross_strip,'--strip-all','-o',stripped,save('input',source))
                original = stripped.read_bytes()
                assert all(word(original,s+4)!=2 for s in directory(original,False))
                guest(original,46)
                changed = trial(original)
                guest(changed,46)
                guest(monitor(changed,CELL,True),1)
                guest(monitor(changed,WATCH),124,True)
        print('Original RX tail, both fixed-address subscribers, distinct symbol roles and later rename verified.')
    print('Ordered DEBUG, original byte, r_debug, NOTE grouping and later three-editor rename verified.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for option in ('selected','broader','upstream','qemu','sysroot','trial'):
        parser.add_argument('--'+option,type=lambda p: Path(p).resolve(),required=option!='trial')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--tail-lean',type=lambda p: Path(p).resolve())
    mode.add_argument('--public-tail',type=lambda p: Path(p).resolve())
    parser.add_argument('--public-family',choices=('broader','selected'),default='broader')
    parser.add_argument('--absolute-debug-root',choices=('transported','stale'),default='transported',
                        help='stale replays the first candidate, including its physical-start-only bound')
    parser.add_argument('--cross-strip',type=lambda p: Path(p).resolve())
    parser.add_argument('--tail-editor-root',type=lambda p: Path(p).resolve(),default=HERE.parents[2]/'editor')
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix='elf-debug-rows-') as directory_name:
        check(parser.parse_args(),Path(directory_name))
