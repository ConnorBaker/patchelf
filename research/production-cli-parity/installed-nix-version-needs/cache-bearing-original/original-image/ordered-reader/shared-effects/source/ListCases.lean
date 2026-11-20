import CrossRoleList
import OldQualify
import PhysicalOwners
import ForcedRun
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open Patchelf.Research Soname OriginalComparison.ForceCLI
namespace OrderedRoleControls
def test (src req : ByteArray) (combined : Bool) : Except String (List (Nat × Nat)) := do
  let pe ← (parse src).mapError reprStr
  let some a := sourceReady src pe.elf | throw "missing original cache source"
  let mut ws := a.x.val
  if combined then
    let f ← OriginalComparison.qualify (singleOptions "out" false) src req pe.elf
    ws := f.words ++ ws
  let ⟨valid⟩ ← demand (Licensed src ws []) "conflicting source words"
  let u ← Projection.table src ws
  let ⟨fmt⟩ ← demand (u.format = a.old.format) "changed format"
  let old ← phtWorlds a.old (fun i => a.old.format.field src a.old.format.program (a.old.phBase i)) .both
  let fresh ← CacheRoles.worlds src ws u
  let ⟨_⟩ ← demand (old.map Prod.fst = fresh.map Prod.fst) "different world occurrences"
  (old.zip fresh).mapM fun ((page,layers,origins),(_,ls,os)) => do
    let pair ← CacheRoles.crossRoleList src ws valid a.old u layers ls origins os fmt
    return (page,pair.after.length)
end OrderedRoleControls
def main (args : List String) : IO Unit := do
  let [source,request] := args | throw (IO.userError "two input paths")
  let src ← IO.FS.readBinFile source
  let req ← IO.FS.readBinFile request
  for c in [false,true] do
    IO.println s!"combined={c} {repr (OrderedRoleControls.test src req c)}"
