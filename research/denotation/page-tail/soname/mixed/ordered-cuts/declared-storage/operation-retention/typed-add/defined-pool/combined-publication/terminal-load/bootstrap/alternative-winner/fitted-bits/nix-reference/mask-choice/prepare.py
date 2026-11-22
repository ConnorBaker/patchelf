"""Instantiate the prior complete fitting comparison with the fixed-window Nix choice."""
from pathlib import Path
import runpy,shutil

def prepare(here,repo,work):
    prior=here.parent
    runpy.run_path(str(prior.parent/'inputs.py'))['sources'](repo,work)
    read=work/'ReadSlot.lean';read.write_text(read.read_text().replace('import Fitted\n','import Patchelf.CLI.Flags\n'))
    shutil.copyfile(prior.parent/'Bits.lean',work/'Bits.lean')
    shutil.copyfile(here/'Clean.lean',work/'Clean.lean')
    text=(prior/'Edit.lean').read_text();old='  let patch := slot.bytes.set! i (FittedBits.choose (← operand b va) first mask)'
    assert text.count(old)==1
    new='''  let current ← operand b va
  let value ← if mode == "fixedClean" then do
    need (mask != 255) "the fixed mask enrolls the whole registered byte"
    pure (NixSlot.choose current mask)
    else pure (FittedBits.choose current first mask)
  let patch := slot.bytes.set! i value'''
    current=text.replace('import Bits\n','import Bits\nimport Clean\n').replace(old,new)
    current=current.replace('def main (args', 'def oneCase (args')
    current += """
def main (args : List String) : IO UInt32 := do
  if let ["sweep",src,addr,dir] := args then
    for mask in [:255] do
      let code ← oneCase [src,addr,"fixedClean",toString mask,dir ++ "/" ++ toString mask]
      if code != 0 then return code
    return 0
  oneCase args
"""
    (work/'Edit.lean').write_text(current)
