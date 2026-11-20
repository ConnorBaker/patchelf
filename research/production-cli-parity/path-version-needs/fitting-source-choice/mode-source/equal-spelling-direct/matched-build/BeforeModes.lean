import OrdinaryModes
open OriginalComparison.ForceCLI
def status (r : Except String α) : String := match r with
  | .ok _ => "ok"
  | .error why => s!"refused {why}"
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let text := "$ORIGIN/providers"
    let dest := "result.so"
    let fit := status (originalCommand src text dest file)
    let id := status (identityCommand src text dest file)
    let mixed := status (mixedCommand src text dest file)
    let combined := match ordinaryModes src text dest file with
      | .ok ⟨(k,_),_⟩ => s!"ok {repr k}"
      | .error why => s!"refused {why}"
    IO.println (repr (file,fit,id,mixed,combined))
