import Patchelf.CLI.Flags
open Patchelf Elf CLI

def main (xs : List String) : IO Unit := do
  let [source, target, raw] := xs | throw (IO.userError "SOURCE TARGET REQUEST")
  let b ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let parsed ← IO.ofExcept ((parse b).mapError (fun e => (ValidateFailure.parseFailed e).message))
  let pe ← IO.ofExcept ((parse out).mapError (fun e => (ValidateFailure.parseFailed e).message))
  let project := fun (f : ByteArray) (e : ElfFile) => (ResolutionCache.cacheOwner f e).map fun n =>
    n.map (fun (idx,runtime) => (idx,runtime.isSome))
  IO.println s!"source={repr (project b parsed.elf)} target={repr (project out pe.elf)}"
  let r := moveOrdinaryPoolUsing b parsed.elf raw.toUTF8 (fun _ => pure out)
  IO.println s!"mover={repr (r.map fun _ => ())}"
