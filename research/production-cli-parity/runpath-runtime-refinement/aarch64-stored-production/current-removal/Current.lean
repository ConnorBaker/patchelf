import Patchelf.Elf.StoredRunpathRemoval
open Patchelf.Elf.ClassView
namespace ProofCheck
def observePair (source result : ByteArray) := do
  let (_,names) ← StoredRunpath.observe source
  let (r,_) ← StoredRunpath.read source
  let (before,_) ← StoredRunpath.observe source
  let (after,ns) ← StoredRunpath.observe result
  let (t,_) ← StoredRunpath.read result
  unless after == before.filter (fun (row : Nat × ByteArray) => row.1 != 15 && row.1 != 29) &&
      names == ns && t.rows == r.rows.filter DynamicRows.retained do throw "fresh removal changed a retained observation"
  return (r.rows.length,t.rows.length,names.size)
end ProofCheck
def main : List String → IO Unit
  | [] => pure ()
  | src :: dst :: more => do
    let (n,m,k) ← IO.ofExcept (ProofCheck.observePair (← IO.FS.readBinFile src) (← IO.FS.readBinFile dst))
    IO.println s!"source rows {n}, output {m}, {k} ordered names"
    main more
  | _ => throw (IO.userError "file pairs required")
#print axioms StoredRunpath.remove_useful
