import Patchelf.CLI.PathOccurrences
open Patchelf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [input,output,req] := args | throw (IO.userError "expected input output request")
  let src ← IO.FS.readBinFile input
  let dst ← IO.FS.readBinFile output
  match pathNameSource src with
  | .error e => IO.println ("source error " ++ e)
  | .ok none => IO.println "source unregistered"
  | .ok (some s) =>
    IO.println s!"linked={s.linked.size} worlds={s.worlds.map fun (p,rs) => (p, rs.length)}"
    let r := CLI.PathOccurrences.check src s req.toUTF8 false dst
    match r with
    | .error e => IO.println ("error " ++ e)
    | .ok bytes => IO.println s!"accept={bytes==dst}"
