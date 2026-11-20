import Certified
open Patchelf.Elf.ClassView.DebugTag

def inspectProof (args : List String) : IO Unit := do
  for p in args do
    let b ← IO.FS.readBinFile p
    match certified b with
    | .error e => IO.println s!"{p} rejected {e}"
    | .ok rv =>
      IO.FS.writeBinFile (p ++ ".certified") rv.bytes
      IO.println s!"{p} accepted {rv.original.size}"

#eval inspectProof (["normal","tag","value","tag-runtime"].map (fun k => "portable/dso-cases/"++k++"/libprobe.so") ++ ["normal","tag","value","value-runtime"].map (fun k => "portable/main-cases/"++k++"/executable"))
