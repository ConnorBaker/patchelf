import Public136
open Patchelf.Elf VersionWord.Joint
def check (args : List String) : IO Unit := do
  for f in args do
    let bs ← IO.FS.readBinFile f
    match VersionWord.Joint.qualify bs with
    | .ok ⟨_⟩ => IO.println (f,"public source-qualified")
    | .error err => IO.println (f,err)
#eval check ["verneed-pointer","versym-pointer","slack-5a0","slack-5b8","slack-5d0"]
