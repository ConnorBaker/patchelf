"""Extract one reached four-field action in the immutable d9 ClassPlacement source."""
marker='/-- Insert a dynamic string reference'
old='''  target ← f.put target f.dynamic (moved strtab) .value addr
  target ← f.put target f.dynamic (moved strsz) .value payload.size
  target ← f.put target f.dynamic (base insertionRow) .tag tag
  target ← f.put target f.dynamic (base insertionRow) .value pathIndex'''
from pathlib import Path

def definition(leaf):
    text = Path(__file__).with_name(leaf + ".lean").read_text()
    return text.split("namespace Patchelf.Elf.ClassView\n", 1)[1].rsplit("end Patchelf.Elf.ClassView", 1)[0]

args='(moved strtab) (moved strsz) (base insertionRow) addr payload.size tag pathIndex'
def variant(source,mode):
    assert source.count(marker)==source.count(old)==1
    if mode in ('list', 'inline'):
        new='  target ← applyStringFields f target (stringFields '+args+')'
        code=definition("SharedFields")
        if mode == "inline":
            code=code.replace("def stringFields", "@[inline] def stringFields")
    else:
        new='  target ← foldStringFields target (fun b => f.put b f.dynamic)\n    '+args
        code=definition("FoldFields")
    return source.replace(marker,code+marker).replace(old,new)
