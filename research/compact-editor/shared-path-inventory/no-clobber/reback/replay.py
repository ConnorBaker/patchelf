"""Reopen each candidate file in a new glibc process."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, struct, subprocess, sys
HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent/'whole-table'))
from package import build, section
TOOL = Path(sys.argv[1]).resolve()
OLD = b'untouched'

def run(*args, **kw):
    return subprocess.run(args, capture_output=True, **kw)

def edit(src, out, *opts, expect=True):
    out.write_bytes(OLD)
    p = run(TOOL, '--no-clobber-old-sections', *opts, '--output', out, src)
    if expect:
        assert p.returncode == 0, p.stderr
    else:
        assert p.returncode != 0 and out.read_bytes() == OLD, p.stderr
    return p

def programs(b):
    start = struct.unpack_from('<Q', b, 32)[0]
    stride, count = struct.unpack_from('<HH', b, 54)
    return [(i, struct.unpack_from('<II6Q', b, i)) for i in range(start, start+count*stride, stride)]

def origin(src):
    _, dyn = section(src, 6)
    p = next(r for _,r in programs(src) if r[0] == 2)
    assert (p[2],p[3],p[5]) == (dyn[4],dyn[3],dyn[5])
    return dyn[4],dyn[5],p[3]

def package(folder):
    src, off, stopped, _ = build(folder, competing=True)
    before = src.read_bytes()
    old,n,va = origin(before)
    assert old == off and struct.unpack_from('<QQQ',before,old+stopped-8) == (133,77,99)
    def guest(f):
        return json.loads(run(sys.executable,HERE.parent/'whole-table/guest.py',f,str(stopped),check=True).stdout)
    original = guest(src)
    assert original['called'] == 17 and original['active_va'] == va and not original['loaded_by_soname']
    solo = folder/'soname-only.so'
    edit(src,solo,'--set-soname','libnewname.so.1')
    g = guest(solo)
    assert g['compiled_strtab_adjusted'] == original['compiled_strtab_adjusted'] == 1
    assert g['called'] == 17 and g['loaded_by_soname'] and g['fixed'] == original['fixed']
    assert solo.read_bytes()[old:old+n] == before[old:old+n]
    print('first SONAME preserves compiled STRTAB operand, identifies loaded library, keeps provider 17')
    old_regions = []
    for stage,opts,name in [('needed',['--add-needed','libextra.so'],False),
                            ('then-soname',['--set-soname','libnewname.so.1'],True)]:
        prev = src.read_bytes()
        pos,sz,_ = origin(prev)
        old_regions.append((pos, prev[pos:pos+sz]))
        target = folder/(stage+'.so')
        edit(src, target, *opts)
        result = target.read_bytes()
        assert all(result[p:p+len(s)] == s for p,s in old_regions)
        assert result[old:old+n] == before[old:old+n]
        g = guest(target)
        assert g['fixed'] == original['fixed'] and g['active_va'] == va
        assert g['called'] == 61 and g['loaded_by_soname'] == name
        assert g['active_mode'] == original['active_mode'] and not g['raw_strtab_relative']
        print(stage,'input',len(prev),'output',len(result),'old-table',(old,n),'new-table',origin(result)[:2],
              'active-va',hex(va),'protection',g['active_mode'],'provider',g['called'],
              'loaded-by-soname',g['loaded_by_soname'],'compiled-strtab',g['compiled_strtab_adjusted'],'live',g['live'])
        src = target
    combined,printed = folder/'combined.so',folder/'printed.so'
    opts = ['--set-soname','libnewname.so.1','--add-needed','libextra.so']
    edit(folder/'original.so',combined,*opts)
    p = edit(folder/'original.so',printed,'--print-soname','--print-needed',*opts)
    assert printed.read_bytes() == combined.read_bytes()
    assert b'libearlier.so\n' in p.stdout and b'libextra.so' not in p.stdout
    assert guest(combined)['called'] == 61 and guest(combined)['loaded_by_soname']
    again = folder/'again.so'
    edit(src,again,'--set-soname','libnewname.so.1')
    assert src.read_bytes() == again.read_bytes()
    edit(src,again,'--set-soname','renamed-again',expect=False)
    edit(src,again,'--set-rpath','/other',expect=False)
    print('combined print and bare identical, same SONAME identity, changed current SONAME and unrelated path refusal')

def mark(b,addr):
    rows,_ = section(b,11)
    count = 0
    for sym in (r for r in rows if r[1] in (2,11)):
        pool = rows[sym[6]][4]
        for off in range(sym[4],sym[4]+sym[5],sym[9]):
            index = struct.unpack_from('<I',b,off)[0]
            if b.startswith(b'declared_read\0',pool+index):
                struct.pack_into('<HQQ',b,off+6,0xfff1,addr,8)
                count += 1
    assert count == 2

def observed(file):
    guest = 'import ctypes as C,sys; f=C.CDLL(sys.argv[1]).observed; f.restype=C.c_uint64; print(f())'
    return int(run(sys.executable,'-c',guest,file,check=True).stdout)

def aliases(folder):
    def link(f,addr):
        run('cc','-fuse-ld=bfd','-O2','-fPIC','-shared',f'-DWATCH={addr}',
            '-Wl,--build-id=none,-z,noseparate-code,-z,max-page-size=4096,-rpath,/old/search',
            HERE/'alias.c','-ldl','-o',f,check=True)
        return bytearray(f.read_bytes())
    base = link(folder/'base.so',0)
    ph = next(i+8 for i,r in programs(base) if r[0]==2)
    rw = next(r for _,r in programs(base) if r[:2]==(1,6))
    delta = rw[3]-rw[2]
    for label,addr in [('RX',ph),('RW',delta+ph),('BSS',rw[3]+rw[5]),
                       ('after-BSS',rw[3]+rw[5]+32),('old-EOF',delta+((len(base)+4095)//4096)*4096-8)]:
        for registered in (False,True):
            src = folder/f'{label}-{registered}.so'
            b = link(src,addr)
            if registered: mark(b,addr)
            src.write_bytes(b)
            if label=='old-EOF': assert addr-delta >= len(b)
            if label=='after-BSS': assert addr > rw[3]+rw[6]
            out = folder/'output.so'
            before = observed(src)
            refusal = registered and label=='RX'
            p = edit(src,out,'--set-soname','/old/search',expect=not refusal)
            if refusal:
                assert b'changed mapped header reading' in p.stderr
                after = 'refusal'
            else:
                after = observed(out)
                assert (before!=after) == (label=='RX')
                if label in ('BSS','old-EOF'): assert before==0
                if label=='after-BSS': assert before!=0
            print(label,'declared',registered,'VA',hex(addr),'before',before,'after',after)

if __name__ == '__main__':
    print('native sha256',hashlib.sha256(TOOL.read_bytes()).hexdigest(),flush=True)
    with TemporaryDirectory(prefix='patchelf-reback-') as path:
        package(Path(path))
        aliases(Path(path))
