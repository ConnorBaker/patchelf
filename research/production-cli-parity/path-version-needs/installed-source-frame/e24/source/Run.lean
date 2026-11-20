import Certify
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded VersionSupport

def main (args : List String) : IO Unit := do
  let [file,path,out] := args | throw (IO.userError "source path output")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source absent")
  let wanted := path.toUTF8
  let p ← IO.ofExcept (MappedPathSet.prepare src s 29)
  let some (picked,ws) ← IO.ofExcept (planPathIndices p.format src wanted p.sites (fun _ => true) p.fixed p.reads)
    | throw (IO.userError "no stored spelling")
  let d ← IO.ofExcept (qualify src ws s)
  let old ← IO.ofExcept (PathVersionNeeds.atSource src s)
  let result := emit src ws
  let some target ← IO.ofExcept (pathNameSource result) | throw (IO.userError "output absent")
  let after ← IO.ofExcept (PathVersionNeeds.atSource result target)
  let stored ← IO.ofExcept (MappedPathSet.stored src s 29 wanted)
  let chosen ← IO.ofExcept (MappedPathSet.chooseSet src (some s) wanted false (.error "ordinary unavailable"))
  let check := PathVersionNeeds.check src s result target
  IO.println s!"source-only qualified {d.val}; sizes {(src.size,result.size)}; plan {picked.map Prod.snd}; actual stored {result == stored}; actual chooser fallback {result == chosen}; changed {result != src}; section/linked+loaded demand equal {old == after}; qualified check {repr check}; section parents {old.1.map List.length}; per-world parents {old.2.map (fun (pg,ls) => (pg,ls.map List.length))}"
  IO.FS.writeBinFile out result
