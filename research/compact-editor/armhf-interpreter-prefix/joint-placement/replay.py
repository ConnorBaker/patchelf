"""Replay a staged i386 placement against the original package process."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

INTERP = b'/lib/ld-linux-aarch64.so.1'
RUNPATH = b'/foo:/bar:/xxxxxxxxxxxxxxx'
SOURCE = 'abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
NATIVE = '747a83358938c92bbc199f4bcec8c161d1701be2e43fbe222edefbab3f6fe727'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def call(args):
    return subprocess.run(args, capture_output=True, env={'LC_ALL': 'C', 'PATH': os.defpath}, timeout=20)


class Elf:
    def __init__(self, data):
        self.data = data
        assert data[:6] == b'\x7fELF\x01\x01'
        _, machine, _, _, ph, sh, _, _, ps, np, ss, ns, names = struct.unpack_from('<HHIIIIIHHHHHH', data, 16)
        assert (machine, ps, ss) == (3, 32, 40)
        self.programs = [(ph + ps*i, struct.unpack_from('<8I', data, ph + ps*i)) for i in range(np)]
        self.sections = [(sh + ss*i, struct.unpack_from('<10I', data, sh + ss*i)) for i in range(ns)]
        self.names = self.sections[names][1][4]

    def section(self, name):
        return next((p,r) for p,r in self.sections if self.data[self.names+r[0]:].split(b'\0',1)[0] == name)

    def program(self, kind):
        return next((p,r) for p,r in self.programs if r[0] == kind)

    def affine(self, va, size):
        hits = [r[1]+va-r[2] for _,r in self.programs if r[0] == 1 and r[6]&4
                and r[2] <= va and va+size <= r[2]+r[4]]
        assert len(hits) == 1
        return hits[0]

    def strings(self):
        def read(offset, length, pool):
            tags = []
            for pos in range(offset, offset+length, 8):
                tag, val = struct.unpack_from('<II', self.data, pos)
                if tag == 0:
                    break
                tags.append((tag,val))
            else:
                raise ValueError('no dynamic terminator')
            if pool is None:
                values = dict(tags)
                pool = self.affine(values[5], values[10]), values[10]
            base, size = pool
            def name(index):
                assert index < size
                end = self.data.index(0, base+index, base+size)
                return self.data[base+index:end].decode()
            return pool, [(t, name(v)) for t,v in tags if t in (1,15,29)]
        _, dynamic = next((p,r) for p,r in self.sections if r[1] == 6)
        _, linked = self.sections[dynamic[6]]
        declared = read(dynamic[4], dynamic[5], (linked[4], linked[5]))
        _, pt = self.program(2)
        mapped = read(self.affine(pt[2], pt[4]), pt[4], None)
        assert declared == mapped
        return declared

    def interp(self):
        _, sh = self.section(b'.interp')
        _, ph = self.program(3)
        assert sh[3:6] == (ph[2],ph[1],ph[4]) and ph[4] == ph[5]
        assert self.affine(ph[2], ph[4]) == ph[1]
        raw = self.data[ph[1]:ph[1]+ph[4]]
        assert raw[-1] == 0 and 0 not in raw[:-1]
        return raw[:-1]


def stage(old, path):
    (retired, extent), old_names = old.strings()
    (fresh, size), new_names = path.strings()
    raw = INTERP + b'\0'
    assert fresh != retired and len(raw) <= extent
    assert old_names == [(1, 'libc.so.6')] and new_names == [(29,RUNPATH.decode()), *old_names]
    assert path.data[fresh:fresh+size] == old.data[retired:retired+extent] + RUNPATH + b'\0'
    assert path.interp() == old.interp()
    load, = [r for _,r in path.programs if r[0] == 1 and r[6]&5 == 5 and
             r[1] <= retired and retired+len(raw) <= r[1]+r[4]]
    va = load[2] + retired - load[1]
    pa = load[3] + retired - load[1]
    a, sh = path.section(b'.interp')
    b, ph = path.program(3)
    out = bytearray(path.data)
    struct.pack_into('<3I', out, a+12, va, retired, len(raw))
    struct.pack_into('<5I', out, b+4, retired, va, pa, len(raw), len(raw))
    out[ph[1]:ph[1]+ph[4]] = bytes(ph[4])
    out[retired:retired+len(raw)] = raw
    final = Elf(bytes(out))
    assert final.interp() == INTERP and final.strings() == path.strings()
    # A consumer retaining this original address still observes the replaced byte.
    at = lambda e: e.data[e.affine(va, 1)]
    observed = [at(e) for e in (old,path,final)]
    assert observed == [0,0,47]
    return final.data, observed


def run(args, d):
    data = args.source.read_bytes()
    assert digest(data) == SOURCE and digest(args.editor.read_bytes()) == NATIVE
    old, path, final = [d/s for s in ('original','path','joint')]
    old.write_bytes(data)
    raw = [args.editor, '--page-size','4096']
    edits = ['--set-interpreter', INTERP, '--set-rpath', RUNPATH]
    final.write_bytes(b'sentinel')
    direct = call([*raw,*edits,'--output',final,old])
    assert direct.returncode == 1 and b'no private LOAD-backed interpreter range' in direct.stderr and final.read_bytes() == b'sentinel'
    call([*raw,'--set-rpath',RUNPATH,'--output',path,old]).check_returncode()
    reverse = call([*raw,'--set-interpreter',INTERP,'--output',final,path])
    assert reverse.returncode == 1 and b'no private LOAD-backed interpreter range' in reverse.stderr and final.read_bytes() == b'sentinel'
    joint, watched = stage(Elf(data), Elf(path.read_bytes()))
    final.write_bytes(joint)
    for f in [old,path,final]:
        f.chmod(0o755)
    readback = call([*raw,'--print-interpreter','--print-rpath','--print-needed',final])
    assert readback.returncode == 0 and readback.stdout == b'\n'.join((INTERP,RUNPATH,b'libc.so.6',b''))
    for flag in ['-rW','-VW','-nW','--dyn-syms']:
        saved = call([args.readelf,flag,old])
        checked = call([args.readelf,flag,final])
        saved.check_returncode()
        checked.check_returncode()
        assert saved.stdout == checked.stdout, flag
    guest = d/'guest'
    (guest/'lib').mkdir(parents=True)
    (guest/'foo').mkdir()
    ld = guest/'lib/ld-linux.so.2'
    libc = guest/'lib/libc.so.6'
    shutil.copyfile(args.ld,ld)
    shutil.copyfile(args.libc,libc)
    for f in [ld,libc]:
        f.chmod(0o755)
    loader = guest/INTERP.decode().lstrip('/')
    loader.symlink_to(ld.name)
    def executions():
        result = [call([args.qemu,'-L',guest,f]) for f in [old,path,final]]
        return [r.returncode for r in result], [r.stdout for r in result], [r.stderr for r in result]
    hello = b'Hello world\n'
    codes, stdout, _ = executions()
    assert (codes,stdout) == ([0,0,0],[hello]*3)
    libc.rename(guest/'foo'/libc.name)
    codes, stdout, err = executions()
    assert (codes,stdout) == ([127,0,0],[b'',hello,hello]) and b'libc.so.6' in err[0]
    # Keep the requested name present as an invalid loader to exclude QEMU host fallback.
    loader.unlink()
    loader.touch()
    broken, stdout, _ = executions()
    assert broken[:2] == [127,0] and broken[2] != 0 and stdout[2] == b''
    return {'sha256': {f.name: digest(f.read_bytes()) for f in [old,path,final]},
            'bytes': [f.stat().st_size for f in [old,path,final]], 'watch_at_original_pool_va':watched,
            'default_libc':[0,0,0], 'only_runpath_libc':codes, 'only_runpath_libc_and_invalid_requested_loader':broken,
            'guest_ld':digest(ld.read_bytes()), 'guest_libc':digest((guest/'foo'/libc.name).read_bytes()),
            'qemu':call([args.qemu,'--version']).stdout.decode().splitlines()[0],
            'readelf':call([args.readelf,'--version']).stdout.decode().splitlines()[0]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['source','editor','qemu','ld','libc','readelf']:
        parser.add_argument('--'+name, required=True, type=Path)
    with tempfile.TemporaryDirectory(prefix='patchelf-i386-place-') as tmp:
        print(json.dumps(run(parser.parse_args(),Path(tmp)), indent=2))
