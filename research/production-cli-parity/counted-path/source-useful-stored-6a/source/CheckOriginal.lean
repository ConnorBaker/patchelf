import Public
import Patchelf.CLI.PathSet
open Patchelf.Elf ClassView CountedStored
def main (args : List String) : IO Unit := do
  let [input,operand,outDir] := args | throw <| IO.userError "source operand outdir"
  let src ← IO.FS.readBinFile input
  let raw ← IO.FS.readBinFile operand
  for force in [false,true] do
    for count in [6,7,8] do
      match original src raw force count with
      | .error why => IO.println s!"force={force} count={count} refused {why}"
      | .ok _ =>
        let orig ← IO.ofExcept (pathNameSource src)
        let res ← IO.ofExcept (MappedPathSet.chooseRawSet src orig raw force (Patchelf.CLI.PathSet.ordinary src raw force 4096 false))
        let file := outDir++"/public-"++toString force++".so"
        IO.FS.writeBinFile file res
        let re ← IO.FS.readBinFile file
        let some s ← IO.ofExcept (pathNameSource re) | throw (IO.userError "emitted source absent")
        IO.println s!"force={force} count={count} admitted=true changed={re != src} storage={s.linked.all (linkedStored raw)} origins={s.worlds.map fun (p,r) => (p,r.length)}"
