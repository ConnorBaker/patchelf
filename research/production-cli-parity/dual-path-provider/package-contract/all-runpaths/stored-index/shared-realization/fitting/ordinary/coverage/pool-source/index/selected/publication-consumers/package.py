"""Exercise two representations of the same FORCE edit under a moved package root."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SELECTED = HERE.parent
WORKLOAD = SELECTED / 'moved-versions/after-clean/native-load.py'
DYNAMIC = SELECTED / 'check-soname-suffix.py'
SONAME = 'libpthread.so.0'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mapped(leaf):
    paths = {line.split()[-1] for line in Path('/proc/self/maps').read_text().splitlines()}
    return [Path(p) for p in paths if Path(p).name == leaf]


def coordinates(path):
    data = path.read_bytes()
    row, name, pool = runpy.run_path(str(DYNAMIC))['dynamic'](data)
    base, = struct.unpack_from('<Q', data, 32)
    step, count = struct.unpack_from('<HH', data, 54)
    phdrs = list(struct.unpack_from('<IIQQQQQQ', data, base+i*step) for i in range(count))

    def file(va, size):
        owners = [h for h in phdrs if h[0] == 1 and h[3] <= va and va + size <= h[3]+h[5]]
        [h] = owners
        return h[2]+va-h[3]

    assert row(9)[1] == 24 and row(11)[1] == 24  # DT_RELAENT, DT_SYMENT
    table = file(row(7)[1], row(8)[1])
    slots = []
    for pos in range(table, table+row(8)[1], 24):
        slot, info, _ = struct.unpack_from('<QQq', data, pos)
        symbol = file(row(6)[1]+(info >> 32)*24, 24)
        string, = struct.unpack_from('<I', data, symbol)
        if data[pool+string:data.index(0, pool+string)] == b'pthread_create':
            assert info & 0xffffffff == 1025  # R_AARCH64_GLOB_DAT
            slots.append(slot)
    [slot] = slots
    return dict(path=name(15), pool=row(5)[1], versym=row(0x6ffffff0)[1], slot=slot)


def child(path, private, competing):
    # The shared workload takes its VERSYM address from argv[3] and dlopens with RTLD_NOW.
    before = mapped(SONAME)
    runpy.run_path(str(WORKLOAD))['load'](path)
    [resident] = mapped(SONAME)
    [image] = mapped(path.name)
    assert image.samefile(path)
    selected, = [name for name, p in [('private', private), ('competing', competing)]
                 if resident.samefile(p)]
    lib = ctypes.CDLL(str(path), mode=os.RTLD_NOW | os.RTLD_LOCAL)
    process = ctypes.CDLL(None)
    ptr = ctypes.c_void_p
    link = ctypes.POINTER(ctypes.c_size_t)()
    process.dlinfo.argtypes = [ptr, ctypes.c_int, ptr]
    assert process.dlinfo(lib._handle, 2, ctypes.byref(link)) == 0
    actual = ptr.from_address(link[0]+coordinates(path)['slot']).value
    class DlInfo(ctypes.Structure):
        _fields_ = [('file',ctypes.c_char_p),('base',ptr),('symbol',ctypes.c_char_p),('addr',ptr)]
    info = DlInfo()
    process.dladdr.argtypes = [ptr, ctypes.POINTER(DlInfo)]
    assert process.dladdr(actual, ctypes.byref(info))
    [libc] = mapped('libc.so.6')
    assert libc.samefile(os.fsdecode(info.file))
    return dict(already_loaded=bool(before), needed=selected,
                slot_owner=libc.name, slot_symbol=info.symbol.decode())


def compare(files, provider):
    names = list(files)
    meta = {n: dict(sha256=sha(p), bytes=p.stat().st_size, **coordinates(p)) for n,p in files.items()}
    out = []
    with tempfile.TemporaryDirectory(prefix='patchelf-two-layouts-') as tmp:
        directory = Path(tmp)
        root = directory/'first-install'
        competing = directory/'competing'/SONAME
        competing.parent.mkdir()
        shutil.copyfile(provider, competing)
        (root/'lib').mkdir(parents=True)
        shutil.copyfile(provider, root/'lib'/SONAME)
        for name,p in files.items():
            (root/name).mkdir()
            shutil.copyfile(p,root/name/'libzstd.so.1')
        for stage in ['before-move', 'after-move']:
            if stage == 'after-move':
                root = root.rename(directory/'relocated-install')
            private = root/'lib'/SONAME
            assert not private.samefile(competing)
            for name in names:
                source = root/name/'libzstd.so.1'
                for preload in [False, True]:
                    env = dict(LC_ALL='C', LD_LIBRARY_PATH=str(competing.parent))
                    if preload:
                        env['LD_PRELOAD'] = str(competing)
                    proc = subprocess.run([sys.executable,'-IS',__file__,'child',source,
                                           str(meta[name]['versym']),private,competing],
                                          env=env,capture_output=True,text=True,timeout=20)
                    if proc.returncode:
                        raise RuntimeError((name,stage,preload,proc.returncode,proc.stderr))
                    *work, last = proc.stdout.splitlines()
                    obs = json.loads(last)
                    assert work[:2] == ['before dlopen','after dlopen'] and len(work)==4
                    assert obs['already_loaded'] == preload
                    assert obs['needed'] == ('competing' if name=='original' or preload else 'private')
                    out.append(dict(stage=stage, file=name, preloaded=preload, **obs, workload=work[2:]))
        assert len({tuple(row['workload']) for row in out})==1
    return dict(files=meta, glibc=os.confstr('CS_GNU_LIBC_VERSION'), machine=os.uname().machine,
                provider_sha256=sha(provider), runs=out)


if __name__ == '__main__':
    if sys.argv[1] == 'child':
        print(json.dumps(child(Path(sys.argv[2]),Path(sys.argv[4]),Path(sys.argv[5]))))
    else:
        names = ['original', 'preferred', 'moved', 'upstream']
        files = {name: Path(path) for name, path in zip(names, sys.argv[1:5], strict=True)}
        print(json.dumps(compare(files, Path(sys.argv[5])), indent=2))
