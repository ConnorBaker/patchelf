"""GNU AArch64 package: two readers of an overlapping relocation-table assignment."""
import argparse
import ctypes as c
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
pool = runpy.run_path(str(HERE/'pool-observation.py'))
readers = pool['READERS']


def guest(file, eager):
    word = c.c_ulong
    class LinkMap(c.Structure):
        _fields_ = [('bias', word), ('name', c.c_char_p), ('dynamic', c.POINTER(word*2))]
    class DlInfo(c.Structure):
        _fields_ = [('file', c.c_char_p), ('base', word), ('symbol', c.c_char_p), ('address', word)]
    libc = c.CDLL(None)
    libc.dlopen.argtypes = [c.c_char_p, c.c_int]
    libc.dlopen.restype = c.c_void_p
    h = libc.dlopen(os.fsencode(file), os.RTLD_NOW if eager else os.RTLD_LAZY)
    assert h
    lib = c.CDLL(None, handle=h)
    m = c.POINTER(LinkMap)()
    assert libc.dlinfo(c.c_void_p(h), 2, c.byref(m)) == 0
    tags = {}
    for t,v in m.contents.dynamic:
        if not t: break
        tags[t] = v
    bias = m.contents.bias
    dest = word.from_address(tags[23]).value
    def owner():
        info = DlInfo()
        got = word.from_address(bias+dest).value
        return Path(os.fsdecode(info.file)).name if libc.dladdr(c.c_void_p(got),c.byref(info)) else "unmapped"
    before = owner()
    print(tags[23]-bias, dest, before, lib.call(), owner(), getattr(lib,'old.so')(), flush=True)


def run(root, native, previous, early, gold):
    def guest_reads(src, via, provider, value):
        for eager in [False,True]:
            q = invoke(src, eager)
            assert q.returncode == 0 and q.stdout.split() == [
                str(via), '131072', provider if eager else src.name, str(value), provider, '46'], (src,q)
    def invoke(src, eager):
        # A real eager call on the intentionally unequal control faults.
        env = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
        if eager: env['LD_BIND_NOW'] = '1'
        return sp.run([sys.executable,'-B',__file__,'--guest',src,str(int(eager))],
                      env=env, capture_output=True,text=True)
    def replace(tool, src, ok, suffix):
        out = src.with_name(src.name+suffix)
        out.write_bytes(b'unpublished')
        q = sp.run([tool,'--replace-needed','libold.so','box','--print-needed','--output',out,src],capture_output=True)
        assert q.stdout == b'libold.so\n' and q.returncode == int(not ok), (src,q)
        assert ok or out.read_bytes() == b'unpublished'
        return out
    if gold:
        assign = runpy.run_path(str(HERE/'gold-needed-hash.py'))['assignment']
        raw = gold.read_bytes()
        expected,_,(src,dst),width = assign(raw)
        for fill in (b'', raw[src:src+1], raw[src:src+width], b'\xa5'):
            origin = bytearray(raw)
            origin[dst:dst+len(fill)] = fill
            f = root/'gold'
            f.write_bytes(origin)
            out = root/'added'
            sp.run([native,'--add-needed','libextra.so.0','--output',out,f],check=True)
            assert out.read_bytes() == expected
    d,*_ = pool['fixture'](root,'A')
    (d/'box').write_bytes((d/'libnew.so').read_bytes())
    raw = pool['alias_case'](d,'old.so').read_bytes()
    ps,ss = readers['rows'](raw)
    sy, = [s for _,s in ss if s[1] == 2]
    def tagged(name, *addresses):
        data = bytearray(raw)
        for i,va in zip([17,14],addresses):
            struct.pack_into('<BBHQQ',data,sy[4]+i*sy[9]+4,1,0,0xfff1,va,1)
        f = d/name
        f.write_bytes(data)
        return f
    held = tagged('held',577)
    old = held.read_bytes()
    packet = pool['plt_table'](old)
    assert packet[2][3:6] == (608,608,24)
    guest_reads(held,608,'libold.so',31)
    moved = replace(native,held,True,'.out')
    fresh = moved.read_bytes()
    found = pool['plt_table'](fresh)
    assert found[2][3:6] == (616,616,24) and found[-1] == packet[-1]
    assert fresh[576:607] == old[576:607] and fresh[607:611] == b'box\0'
    assert sum(a != b for a,b in zip(old,fresh,strict=True)) == 18
    guest_reads(moved,616,'box',79)
    for name,va,keep in [('stable',818,True),('source',608,False),('destination',618,False)]:
        f = tagged(name,577,va)
        out = replace(native,f,keep,'.out')
        if keep:
            assert f.read_bytes()[va] == out.read_bytes()[va]
            guest_reads(out,616,'box',79)
        if va == 618:
            alternative,_,_,_ = pool['move_plt'](f.read_bytes())
            out.write_bytes(alternative)
            assert all(alternative[at] == f.read_bytes()[at] for at in [577,618])
            guest_reads(out,816,'box',79)
    neighbor = tagged('prior',575)
    if previous:
        original = replace(previous,neighbor,True,'.old')
        assert replace(native,neighbor,True,'.out').read_bytes() == original.read_bytes()
        if early:
            assert replace(early,neighbor,True,'.early').read_bytes() != original.read_bytes()
    ph, = [p for p,s in ps if s[0] == 1 and s[1] == 5]
    entries = readers['roots'](old,ps,ss)[0]
    stop = max(word+8 for _,_,word in entries)
    for dest in [632,880]:
        b = bytearray(old)
        struct.pack_into('<I',b,ph+4,7)
        struct.pack_into('<QQ',b,ph+32,896,896)
        assert not any(b[840:864]) and not any(b[stop:stop+64])
        struct.pack_into('<QQq',b,840,dest,1027,0)
        for j,(tag,value) in enumerate([(7,840),(8,24),(9,24)]):
            struct.pack_into('<QQ',b,stop+16*j,tag,value)
        f = d/str(dest)
        f.write_bytes(b)
        guest_reads(f,608,'libold.so',31)
        out = replace(native,f,dest==880,'.out')
    guest_reads(out,616,'box',79)
    bad = bytearray(out.read_bytes())
    struct.pack_into('<Q',bad,840,632)
    f = d/'unchecked'
    f.write_bytes(bad)
    assert invoke(f,False).stdout.split()[-3:] == ['79','box','46']
    assert invoke(f,True).returncode == -11


if __name__ == '__main__':
    if sys.argv[1:2] == ['--guest']:
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        guest(sys.argv[2],bool(int(sys.argv[3])))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument('native',type=Path)
        parser.add_argument('--previous',type=Path)
        parser.add_argument('--early',type=Path)
        parser.add_argument('--gold',type=Path,help='original case 12 app generated by the pinned property test')
        with TemporaryDirectory(prefix='elf-table-readers-') as workspace:
            run(Path(workspace),**vars(parser.parse_args()))
