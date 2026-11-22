import MovedCleanup
open Patchelf Elf ClassView MappedPathSet PoolSource
def main (args : List String) : IO Unit := do
  let [path, policy] := args | throw (IO.userError "file policy")
  let a ← IO.FS.readBinFile path
  match Moved.qualify a "$ORIGIN/../lib".toUTF8 (policy=="adaptive") with
  | .error why => IO.println s!"refused={why}"
  | .ok ⟨r,_⟩ => IO.println (repr (r.combinedWords.map (fun (s,x) => (s.pos,x.size))))
