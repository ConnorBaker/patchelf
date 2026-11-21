import OriginalFamily

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet
open CanonicalFitting PackageRpath PackageRpath.Ordinary

theorem noFileWitness (s : PathNameSource) (a : supported s = true) (b : bounded s = true) :
    ¬ FileFacts src pe s := by
  intro h
  rcases h.cleanup with x | x
  · simp [a] at x
  · simp [b] at x

private def status (r : Except String α) : String :=
  match r with | .ok _ => "accepted" | .error e => e

def main (args : List String) : IO Unit := do
  let [name,request,stage] := args | throw (IO.userError "expected ORIGINAL REQUEST SCRATCH_STAGE")
  let src ← IO.FS.readBinFile name
  let text := request.toUTF8
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source roles")
  let os ← IO.ofExcept (Payload.original src)
  IO.println s!"bound: {status (Fitting.bound opts src text os.reads)}"
  IO.println s!"fileFacts: {status (fileFacts src pe roles)}"
  let sel ← IO.ofExcept (select opts src text pe.elf)
  IO.FS.writeBinFile stage (sel.val.image opts src text)
  IO.println s!"slot={sel.val.lo}..{sel.val.hi} pool={sel.val.poolAt}"
  IO.println s!"wire: {status (OrdinaryValidity.selected sel.val src text)}"
  let ws := OrdinaryRetained.fields sel.val src text
  let roots := VersionSupport.Fitting.versionAtRangeOn src text roles ws
    ⟨sel.val.poolAt,sel.val.hi+1⟩ sel.val.lo (sel.val.hi-sel.val.lo)
  IO.println s!"versionAtRangeOn: {status roots}"
  IO.println s!"retained: {status (OrdinaryRetained.selected sel.val src text)}"
