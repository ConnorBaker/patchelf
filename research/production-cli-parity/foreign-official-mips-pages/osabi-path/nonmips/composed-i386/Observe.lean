import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView
 def main (args : List String) : IO Unit := do
  for p in args do
    let b ← IO.FS.readBinFile p
    IO.println s!"FILE {p} ABI {b[7]?}"
    match mipsPathObjects b with
    | .error e => IO.println s!"ERR {e}"
    | .ok vals =>
      for (page,os) in vals do
        for (t,j,_,n,bytes) in os do
          if n == 1 then IO.println s!"OBJECT {page} {t} {j} {n} {bytes.map (·.toList)}"
