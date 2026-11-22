import Joined
open Patchelf Elf CLI StoredNeeded
def main (args : List String) : IO Unit := do
  let [path,dest] := args | throw (IO.userError "source destination")
  let src ← IO.FS.readBinFile path
  match CoupledAdd.publication src "x".toUTF8 dest path with
  | .error e => IO.println s!"refused {e}"
  | .ok p =>
    IO.FS.writeBinFile dest (emit src p.target.o.q.ws)
    IO.println s!"published {p.keep.length} {p.target.o.q.ws.length} {p.areas.length} {String.fromUTF8? p.target.o.text}"
