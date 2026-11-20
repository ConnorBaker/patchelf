import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "input")
  let src ← IO.FS.readBinFile file
  let out ← IO.ofExcept (ClassView.setClassPath src "libc.so.6".toUTF8 false none 4096 false)
  for (stage,b) in [("original",src),("pure-target",out)] do
    match parse b with
    | .error e => IO.println s!"{stage}: parse {repr e}"
    | .ok _ => match validateBytes b with
      | .error e => IO.println s!"{stage}: validation {repr e}"
      | .ok _ => IO.println s!"{stage}: parsed and validated"
  match ClassView.retainRuntimeRelocations src out with
  | .ok _ => IO.println "effective relocations retained"
  | .error e => IO.println s!"effective relocations: {e}"
