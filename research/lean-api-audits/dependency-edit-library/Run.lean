import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for (label,flags) in [("remove",["--remove-needed","libfoo.so"]),
        ("absent",["--remove-needed","missing.so"]),("balanced",["--remove-needed","libfoo.so","--add-needed","libfoo.so"]),
        ("cache-add",["--remove-needed","libbar.so","--add-needed","libbar.so"]),
        ("add",["--add-needed","libzzz.so"])] do
      let target := file ++ "." ++ label
      IO.FS.writeBinFile target "SENTINEL".toUTF8
      let rc ← runFlags (flags ++ ["--output",target,file])
      let out ← IO.FS.readBinFile target
      IO.println s!"{file} {label} {rc} {out.size} identity={out==src}"
