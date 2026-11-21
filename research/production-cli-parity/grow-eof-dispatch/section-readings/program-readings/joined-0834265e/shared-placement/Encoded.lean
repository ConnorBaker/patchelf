import Equality
import Patchelf.Elf.Parser
import Patchelf.Elf.Encoder
open Patchelf.Elf

def main (args : List String) : IO Unit := do
  let .ok p := parse (← IO.FS.readBinFile args.head!) | throw (IO.userError "parse")
  let e := p.elf
  let masks : List (String × Option (Array Bool)) := [
    ("absent", none), ("empty", some #[]),
    ("dynstr", some (e.sections.mapIdx fun i _ => e.dynstrIdx == some i)),
    ("writable", some (e.sections.map fun s => s.flags &&& 1 != 0))]
  for (label,mask) in masks do
    for shared in [false,true] do
      let actual := encodeBody (growEOFWith none e mask shared)
      let old := encodeBody (priorGrow none e mask shared)
      unless actual == old do throw (IO.userError label)
      IO.FS.writeBinFile (args[1]! ++ "/" ++ label ++ "-" ++ toString shared) actual
