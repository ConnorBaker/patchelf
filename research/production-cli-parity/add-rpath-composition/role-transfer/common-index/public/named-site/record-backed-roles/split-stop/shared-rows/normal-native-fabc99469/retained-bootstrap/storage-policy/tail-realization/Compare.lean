import Patchelf.Elf.BootstrapPrefix
open Patchelf Elf ClassView BootstrapPrefix
def main (args : List String) : IO Unit := do
  let [old,new] := args | throw (IO.userError "two files required")
  let a ← IO.FS.readBinFile old
  let b ← IO.FS.readBinFile new
  let areas ← IO.ofExcept (oldAreas a)
  let before ← IO.ofExcept (observed a areas)
  let after ← IO.ofExcept (observed b areas)
  let v ← IO.ofExcept (view b)
  let d ← IO.ofExcept (v.section b ".dynamic")
  let atNew := fun file => (observed file [⟨d.addr,1⟩]).isOk
  IO.println (repr ((← IO.ofExcept (routing a)) == (← IO.ofExcept (routing b)),before == after,atNew a,atNew b,
    before.map (fun (page,worlds) => (page,worlds.length))))
