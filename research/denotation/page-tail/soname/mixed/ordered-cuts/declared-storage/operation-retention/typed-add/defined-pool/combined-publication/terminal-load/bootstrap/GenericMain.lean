import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO UInt32 := do
  let admitted :: rest := args | throw (IO.userError "REGISTERED-PATH followed by patchelf options/files")
  let site : BootstrapSite := ⟨(115408,18256),115412,416⟩
  runFlags rest false (fun p => if p.toString == admitted then [site.consumer] else [])
