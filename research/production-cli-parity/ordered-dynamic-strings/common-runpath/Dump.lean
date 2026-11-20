import FreshCommon
open Patchelf.Elf.ClassView.StoredRunpath
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    match splitObserve src with
    | .error e => IO.println (reprStr (path,e))
    | .ok ((ps,ks),ns) =>
      let rows := fun (rs : List (Nat × ByteArray)) => rs.map fun (t,s) => (t,s.data.toList)
      IO.println (reprStr (path,rows ps,rows ks,ns.toList.map (Option.map (·.data.toList))))
