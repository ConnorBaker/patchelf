"""Check a registered DT_STRTAB byte on the official cached ADD executable.

Invoke with EDITOR CACHED_MAIN LIBDIR for the original Automake file (SHA-256 b2d61000...).
For a fresh build use stable-version-inputs.sh --prepare DIR, then
pool-pointer.py EDITOR DIR/main DIR --prepare-with OLD_EDITOR. The same-width temporary
RUNPATH changes the file hash. Both inputs have the same measured pointer, NEEDED and
field coordinates. OLD_EDITOR is the broader f484a71c native. The original requests NOW.
"""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import shutil
import subprocess as sp
import tempfile


def observe(file, watched, expected, byte, lib, probe):
    for now in (False, True):
        env = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
        env.update(LD_LIBRARY_PATH=str(lib), LD_PRELOAD=str(probe), WATCH_VA=str(watched))
        if now:
            env['LD_BIND_NOW'] = '1'
        r = sp.run([file], env=env, capture_output=True)
        assert r.returncode == 46, (file,r)
        [line] = [s.split() for s in r.stderr.decode().splitlines() if s.startswith('PROBE ')]
        base, field, pointer, offset = (int(n,16) for n in line[1:5])
        assert base % 65536 == 0 and field == 0x1fe28 and pointer == base+offset
        assert (offset,int(line[5]),line[6:]) == (expected,byte,['131','libfoo.so','0'])


def check(work, editor, original, lib):
    raw = original.read_bytes()
    word = lambda p: struct.unpack_from('<Q',raw,p)[0]
    sht = word(40)
    nsec = struct.unpack_from('<H',raw,60)[0]
    [tab] = [word(h+24) for h in range(sht,sht+64*nsec,64) if struct.unpack_from('<I',raw,h+4)[0] == 2]
    record = tab+33*24
    probe = work/'probe.so'
    sp.run(['gcc','-shared','-fPIC',Path(__file__).with_suffix('.c'),'-o',probe],check=True)
    old = sp.check_output([editor,'--print-rpath',original]).decode().strip()
    assert old.endswith('/libsA') and word(0xfe28) == 0x9d0
    request = old[:-1]+'C'
    named = lambda p: b'.note.nixos.ldcache' in sp.check_output(['readelf','-SW',p])
    assert named(original)
    for name, delta, pad, result in [('plain',None,0,0xd00),('subscribed',0,0,None),
                                      ('neighbor',-1,0,0xd00),('supplied',0,208,0xdd0)]:
        b = bytearray(raw)
        watched = 0x1fe28+(delta or 0)
        if delta is not None:
            assert b[record+4] == 4  # first FILE symbol, .symtab[33]
            struct.pack_into('<BBHQQ',b,record+4,1,0,0xfff1,watched,1)
        if pad:
            header = word(32)+2*56
            assert struct.unpack_from('<II',b,header) == (1,5)
            assert word(header+32) == word(header+40) == 0xd00 and not any(b[0xd00:0xd00+pad])
            struct.pack_into('<QQ',b,header+32,0xd00+pad,0xd00+pad)
        src = work/name
        src.write_bytes(b)
        src.chmod(0o755)
        observe(src,watched,0x9d0,0 if delta==-1 else 208,lib,probe)
        products = []
        for prints in (False,True):
            out = work/(name+str(prints))
            out.write_bytes(b'CANARY')
            out.chmod(0o755)
            cmd = [editor,*(['--print-rpath'] if prints else []),'--add-rpath',request,'--output',out,src]
            r = sp.run(cmd,capture_output=True)
            assert r.stdout == ((old+'\n').encode() if prints else b'')
            if result is None:
                assert r.returncode and out.read_bytes() == b'CANARY', r
            else:
                assert r.returncode == 0 and not named(out), r
                assert sp.check_output([editor,'--print-rpath',out]) == (old+':'+request+'\n').encode()
                observe(out,watched,result,0 if delta==-1 else result%256,lib,probe)
                products.append(out.read_bytes())
        assert not products or products[0] == products[1]
        print(name,hex(watched), 'retained output destination' if result is None else hex(result))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prepare-with', type=Path, help='use the earlier editor to SET/BUILD on a supplied clean upstream main')
    for arg in ['editor','cached_main','provider_directory']:
        parser.add_argument(arg,type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-pool-pointer-') as tmp:
        work = Path(tmp)
        original, lib = args.cached_main.resolve(), args.provider_directory.resolve()
        if args.prepare_with:
            # The official path has 82 bytes. Its contents affect the NOTE and file hash.
            width = 82-len(os.fsencode(work))-len('//libsA')
            assert width > 0
            path = work/('p'*width)/'libsA'
            path.mkdir(parents=True)
            shutil.copyfile(lib/'libfoo.so',path/'libfoo.so')
            cached = work/'cached'
            sp.run([args.prepare_with,'--set-rpath',path,'--output',cached,original],check=True)
            sp.run([args.prepare_with,'--build-resolution-cache',cached],check=True)
            original = cached
        print('cached source SHA-256',hashlib.sha256(original.read_bytes()).hexdigest())
        check(work,args.editor.resolve(),original,lib)
