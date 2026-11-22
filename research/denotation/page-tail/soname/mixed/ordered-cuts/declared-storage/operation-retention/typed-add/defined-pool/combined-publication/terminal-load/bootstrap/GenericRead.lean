import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let orig :: targets := args | throw (IO.userError "ORIGINAL TARGETS...")
  let a ← IO.FS.readBinFile orig
  let site : BootstrapSite := ⟨(115408,18256),115412,416⟩
  for tgt in targets do
    let b ← IO.FS.readBinFile tgt
    IO.println (repr ((← pure (bootstrapReading site b)).map (fun (s,r) => (s.1,s.2.size,r.size,r.filter (fun (v : Nat × Nat) => v.1 == 15 || v.1 == 29)))))
    IO.println (repr (checkFileContext {consumers := [site.consumer]} a b))
