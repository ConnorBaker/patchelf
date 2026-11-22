"""Keep an extra, explicitly registered reading of a RUNPATH index in glibc's live DSO."""
import argparse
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
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def loaded(path):
    class LinkMap(ctypes.Structure):
        _fields_ = [('address', ctypes.c_void_p), ('name', ctypes.c_char_p),
                    ('dynamic', ctypes.POINTER(ctypes.c_uint64))]

    lib = ctypes.CDLL(str(path))
    m = ctypes.POINTER(LinkMap)()
    info = ctypes.CDLL(None).dlinfo
    info.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    assert info(lib._handle, 2, ctypes.byref(m)) == 0  # RTLD_DI_LINKMAP
    dyn = m.contents.dynamic
    indices = []
    for n in range(256):
        if not dyn[2*n]:
            break
        if dyn[2*n] == 29:
            indices.append(dyn[2*n+1])
    else:
        raise ValueError('missing dynamic terminator')
    index, = indices
    return dict(index=index, bit3=bool(index & 8), provider=lib.value())


CHECK = '''import Index
open Patchelf.Elf ClassView MappedPathSet
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "package/source"
  for name in ["first", "second"] do
    let out ← IO.FS.readBinFile ("package/" ++ name)
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "result roles")
    let expected := mapStrings (fun refs =>
      (observePathRole refs).retained ++ [(29,some (request refs "x".toUTF8))]) s.meaning
    unless normalize t.meaning == expected && policies t == policies s do throw (IO.userError "roles")
    IO.ofExcept (retainChanged src out)
    IO.ofExcept (PathVersionNeeds.check src s out t)
    IO.println name
'''


def experiment(sdk, lib):
    for name, expected in json.loads((HERE / 'interfaces.json').read_text()).items():
        facet = lib / (name.replace('.', '/') + '.olean')
        assert hashlib.sha256(facet.read_bytes()).hexdigest() == expected, name
    parent = runpy.run_path(str(HERE / 'replay.py'))
    env = {k: v for k, v in os.environ.items() if not k.startswith('LD_')}
    with TemporaryDirectory(prefix='patchelf-enrolled-index-') as td:
        w = Path(td)
        pkg = w / 'package'
        parent['generate'](pkg)
        env.update(LEAN_PATH=str(w)+os.pathsep+str(lib), PATH=str(sdk)+os.pathsep+env['PATH'])
        raw = bytearray((pkg/'aligned').read_bytes())
        sections = parent['base'].fixture.sections(raw)
        mapped = sections['.dynstr'][2]
        linked = sections['.linked_names'][2]
        assert raw[mapped[4]+54:mapped[4]+64] == b'abcdefghij'
        raw[mapped[4]+54:mapped[4]+64] = b'$ORIGIN:x\0'
        (pkg/'source').write_bytes(raw)
        def offsets(s, requested):
            data = raw[s[4]:s[4]+s[5]]
            return [i for i in range(len(data)) if data.startswith(requested+b'\0', i)]
        candidates = [offsets(linked,b'$XRIGIN:x'), offsets(mapped,b'$ORIGIN:x')]
        assert candidates == [[44, 54], [27, 44, 54]], candidates
        def command(args):
            return subprocess.run(args,cwd=w,env=env,capture_output=True,text=True,check=True).stdout.strip()
        shutil.copyfile(HERE/'Index.lean', w/'Index.lean')
        command([sdk/'lean','-DwarningAsError=true','-o','Index.olean','Index.lean'])
        first = command([sdk/'lean','--run','Index.lean',pkg/'source',pkg/'first'])
        assert first == 'index=44 roles=11', first
        # Exercise the other feasible scalar encoding on the same physical field.
        dynamic = sections['.dynamic'][2]
        fields = [i+8 for i in range(dynamic[4],dynamic[4]+dynamic[5],16)
                  if struct.unpack_from('<Q',raw,i)[0] == 29]
        field, = fields
        assert struct.unpack_from('<Q',raw,field)[0] == 65
        result = bytearray(raw)
        struct.pack_into('<Q',result,field,44)
        assert result == (pkg/'first').read_bytes()
        struct.pack_into('<Q',result,field,54)
        (pkg/'second').write_bytes(result)
        (w/'Check.lean').write_text(CHECK)
        assert command([sdk/'lean','-DwarningAsError=true','Check.lean']).splitlines() == ['first','second']
        moved = w / 'relocated-package'
        pkg.rename(moved)
        pkg = moved
        readings = {}
        for name in ['source','first','second']:
            f = pkg/name
            readings[name] = dict(sha256=hashlib.sha256(f.read_bytes()).hexdigest(),
                                  **json.loads(command([sys.executable, '-IB', __file__, '--load',f])))
        assert [(r['index'],r['bit3'],r['provider']) for r in readings.values()] == [
            (65,False,37), (44,True,37), (54,False,37)]
        return dict(linked_candidates=candidates[0],mapped_candidates=candidates[1],
                    shared_field_file_offset=field, readers=readings)


if __name__ == '__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--load':
        print(json.dumps(loaded(Path(sys.argv[2]))))
    else:
        parser = argparse.ArgumentParser()
        parser.add_argument('sdk',type=Path)
        parser.add_argument('lib',type=Path)
        a = parser.parse_args()
        print(json.dumps(experiment(a.sdk.resolve(), a.lib.resolve()),indent=2))
