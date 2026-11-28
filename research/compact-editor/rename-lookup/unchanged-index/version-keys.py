"""Compare the ordinary readers on the GNU provider from replay.build(dir, 'gnu').
Supply the broader Lean and V2 Lean executables/wrappers with their respective LEAN_PATH.
"""
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

fixture = runpy.run_path(str(Path(__file__).with_name('replay.py')))
broad = """import Editor.SymbolRename
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "A B")
  let x ← IO.ofExcept (Editor.SymbolRename.read (← IO.FS.readBinFile a))
  let y ← IO.ofExcept (Editor.SymbolRename.read (← IO.FS.readBinFile b))
  IO.println s!"broader {x == y}; {x.names.size} ordinals; {x.indices.length} hash; {x.versions.isSome}"
"""
trial = """import ElfTheory.RenamePlacement
open ElfTheory.RenamePlacement
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "A B")
  let some x := observe (← IO.FS.readBinFile a) | throw (IO.userError "left refused")
  let some y := observe (← IO.FS.readBinFile b) | throw (IO.userError "right refused")
  IO.println s!"trial {x == y}; controls {x.controls == y.controls}; all other fields {({x with controls := y.controls} == y)}"
"""


def check(work, provider, broader_lean, trial_lean):
    raw = bytearray(provider.read_bytes())
    (table, word), (_, spelling), locals_, _ = fixture['raw_symbol'](provider)
    struct.pack_into('<BBHQQ',raw,locals_[0]+4,1,0,table,word,1)
    old, new = work/'old.so', work/'new.so'
    old.write_bytes(raw)
    shoff, = struct.unpack_from('<Q',raw,40)
    count, = struct.unpack_from('<H',raw,60)
    sec = fixture['SH']
    (ver,) = (r for r in sec.iter_unpack(raw[shoff:shoff+count*sec.size]) if r[1] == 0x6ffffffd)
    pos = ver[4]
    while True:
        idx, = struct.unpack_from('<H',raw,pos+4)
        if idx in (2,3):
            struct.pack_into('<H',raw,pos+4,5-idx)
        step, = struct.unpack_from('<I',raw,pos+16)
        if not step:
            break
        pos += step
    new.write_bytes(raw)
    assert sum(x != y for x,y in zip(old.read_bytes(),raw)) == 2
    for file, expected in [(old,(11,22)),(new,(22,11))]:
        actual = fixture['native_lookup'](file,'vAb',word,spelling)[1:3]
        assert actual == expected
        print(file.name,actual)
    test = work/'Check.lean'
    for lean,code,expected in [
            (broader_lean,broad,"broader true; 44 ordinals; 1 hash; true"),
            (trial_lean,trial,"trial false; controls false; all other fields true")]:
        test.write_text(code)
        assert subprocess.check_output([lean,'--run',test,old,new],text=True).strip() == expected


if __name__ == '__main__':
    with TemporaryDirectory() as d:
        check(Path(d), Path(sys.argv[1]).resolve(), *sys.argv[2:])
