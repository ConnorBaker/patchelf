"""Compare a joint original assignment with two successive public SETs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / 'theory/tests'))
from conda_zstd import PREFIX, OLD, ALIAS, PAYLOAD, paths
from path_policy import READERS, roots
from replacement_command import COMMAND


def run(*args, **kw):
    return subprocess.run(args, check=True, capture_output=True, **kw)


def joint(src, out, name):
    return subprocess.run(['lake', 'env', 'lean', '--run', HERE/'Mode.lean', src, name, out],
                          cwd=ROOT/'theory', check=False).returncode


def public(src, out, *args):
    return subprocess.run([COMMAND, *args, '--output', out, src], capture_output=True).returncode


def library(directory, probe=None):
    src, mid, out, seq = [directory/i for i in ('in.so','mid.so','out.so','seq.so')]
    old, new = b'$ORIGIN/old-directory', b'$ORIGIN/q'
    run('cc', '-shared', '-nostdlib', '-fPIC', '-Wl,--disable-new-dtags,--build-id=none', b'-Wl,-rpath,'+old,
        '-x', 'c', '-', '-o', src, input=b'''extern unsigned char __ehdr_start[];
unsigned char marker = 1;
unsigned at(unsigned long displacement) {return __ehdr_start[displacement];}''')
    raw = src.read_bytes()
    _, ss = READERS['rows'](raw)
    _, fields, _ = roots(raw)
    dyn, = [(i,s) for i,(_,s) in enumerate(ss) if s[1] == 6]
    idx, operand = next((v,p) for k,v,p in fields if k == 15)
    tag = dyn[1][3] + operand-8-dyn[1][4]
    pool = ss[dyn[1][6]][1]
    address = pool[3]+idx
    sites = []
    for _,s in ss:
        if s[1] in (2,11):
            for p in range(s[4],s[4]+s[5],24):
                i, = struct.unpack_from('<I',raw,p)
                if READERS['spelling'](raw,ss[s[6]][1][4]+i) == b'marker':
                    sites.append(p)
    assert len(sites) == 2
    # The separately loaded process reads both original addresses even when no ELF object claims them.
    code = '''import ctypes as c, sys
p=c.CDLL(sys.argv[1]); read=p.at; read.argtypes=(c.c_ulong,); read.restype=c.c_uint
tag, pos=map(int,sys.argv[2:]); data=bytes(read(pos+i) for i in range(32)).split(b"\\0")[0]
print(read(tag),c.c_ubyte.in_dll(p,'marker').value,data.hex())'''
    def live(file):
        tag_byte, marked, value = run(sys.executable,'-c',code,file,str(tag),str(address)).stdout.split()
        return int(tag_byte),int(marked),bytes.fromhex(value.decode())
    for name,delta in [('tag',0),('neighbor',1)]:
        original = bytearray(raw)
        for p in sites:
            struct.pack_into('<HQQ',original,p+6,dyn[0],tag+delta,1)
        src.write_bytes(original)
        assert live(src) == (15,15 if delta==0 else 0,old)
        if probe is not None:
            probe(name, src, new)
        assert public(src,mid,'--force-rpath','--set-rpath',new) == 0
        assert live(mid) == (15,15 if delta==0 else 0,new)
        stage2 = public(mid,seq,'--set-rpath',new)
        status = joint(src,out,new)
        assert status == stage2 == (1 if delta==0 else 0), (name,status,stage2)
        if not status:
            assert out.read_bytes() == seq.read_bytes() and live(out) == (29,0,new)
            # Both original representations already admit this spelling.
            assert public(src,seq,'--set-rpath','at') == joint(src,out,b'at') == 0
            assert paths(out) == paths(seq) == [(b'RUNPATH',b'at')]
            assert live(seq) == (29,0,old) and live(out) == (29,0,b'at')
            print('resident spelling at: original VA still reads',old,'on selected and at on joint')
        print(name,'original VA',hex(tag+delta),'first stage 0, second',stage2,'joint',status,flush=True)


def conda(directory):
    src = PREFIX/'bin/zstd'
    name = b'$ORIGIN/p'
    mid, stage, direct, exe = [directory/i for i in ('first','second','joint','zstd')]
    assert public(src,stage,'--set-rpath',name,'--replace-needed',OLD,ALIAS) == 1
    assert public(src,mid,'--force-rpath','--set-rpath',name) == 0
    assert public(mid,stage,'--set-rpath',name,'--replace-needed',OLD,ALIAS) == 0
    assert joint(src,direct,name) == 0
    assert public(direct,exe,'--replace-needed',OLD,ALIAS) == 0
    assert stage.read_bytes() == exe.read_bytes() and paths(exe) == [(b'RUNPATH',name)]
    exe.chmod(0o755)
    providers = directory/'p'
    providers.mkdir()
    shutil.copy2(PREFIX/'lib/libzstd.so.1',providers/os.fsdecode(ALIAS))
    shutil.copy2(PREFIX/'lib/libz.so.1',providers/'libz.so.1')
    env = {'PATH':'/usr/bin:/bin','LC_ALL':'C'}
    compressed = run(exe,'-qc',env=env,cwd='/',input=PAYLOAD).stdout
    assert compressed == run(src,'-qc',env=env,cwd='/',input=PAYLOAD).stdout
    assert run(exe,'-dqc',env=env,cwd='/',input=compressed).stdout == PAYLOAD
    (providers/os.fsdecode(ALIAS)).unlink()
    missing = subprocess.run([exe,'-dqc'],env=env,cwd='/',input=compressed,capture_output=True)
    assert missing.returncode == 127 and ALIAS in missing.stderr
    print('Conda zstd: equal files;',len(PAYLOAD),'round-tripped; withdrawn exit',missing.returncode)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        library(Path(tmp))
        conda(Path(tmp))
