import GlibcPHTObserver
import DirectBoundary
import Lean
namespace ElfDenotation.GlibcPHTObserver
open NameOnly.RuntimeCore Growth

/-- Exactly the nonzero contribution of one row to glibc's ordered selection. -/
def contribution (page phoff phnum : Nat) (p : Program) : Option Nat :=
  if covers page phoff phnum p then
    let address := linkAddress page phoff p
    if address = 0 then none else some address
  else none

theorem scan_eq_contributions (rows : List Program) :
    scan page phoff phnum rows =
      (rows.filterMap (contribution page phoff phnum)).headD 0 := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    by_cases cover : covers page phoff phnum p = true
    · by_cases zero : linkAddress page phoff p = 0
      · simp [scan, contribution, cover, zero, ih]
      · simp [scan, contribution, cover, zero]
    · have missing : covers page phoff phnum p = false := by simpa using cover
      simp [scan, contribution, missing, ih]

/-- Changed, inserted or removed rows are allowed when their actual ordered
nonzero contributions agree; the PHT offsets/counts may themselves differ. -/
theorem scan_eq_of_contributions
    (same : left.filterMap (contribution page phoff phnum) =
      right.filterMap (contribution page' phoff' phnum')) :
    scan page phoff phnum left = scan page' phoff' phnum' right := by
  rw [scan_eq_contributions, scan_eq_contributions, same]

/-- Executable comparison returns the selected address with BOTH scan equations;
its certificate consumes the general theorem on the actual input lists. -/
def certify (page leftOffset leftCount rightOffset rightCount : Nat)
    (left right : List Program) : Except String {selected : Nat //
      scan page leftOffset leftCount left = selected ∧
      scan page rightOffset rightCount right = selected} :=
  if same : left.filterMap (contribution page leftOffset leftCount) =
      right.filterMap (contribution page rightOffset rightCount) then
    .ok ⟨scan page leftOffset leftCount left,rfl,
      (scan_eq_of_contributions same).symm⟩
  else .error "ordered PHT contributions differ"

private def result (value : Except String Nat) : Lean.Json :=
  match value with
  | .ok n => Lean.Json.mkObj [("ok",Lean.toJson n)]
  | .error e => Lean.Json.mkObj [("error",Lean.toJson e)]

private def describe (page : Nat) (value : SharedDocument.Image) : Lean.Json :=
  Lean.Json.mkObj [
    ("phoff",Lean.toJson value.header.phoff.val),
    ("phnum",Lean.toJson value.header.phnum.val),
    ("contributions",Lean.toJson (value.programs.filterMap
      (contribution page value.header.phoff.val value.header.phnum.val))),
    ("rows",Lean.toJson (value.programs.map fun p =>
      (p.kind.val,contribution page value.header.phoff.val value.header.phnum.val p))),
    ("scan",Lean.toJson (scan page value.header.phoff.val value.header.phnum.val value.programs)),
    ("observer",result (image page 0 value))]

def main (args : List String) : IO Unit := do
  let [sourcePath,targetPath] := args | throw (IO.userError "source target")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile sourcePath)
  let target := Buffer.ofByteArray (← IO.FS.readBinFile targetPath)
  let .ok before := DirectBoundary.readBoundary source | throw (IO.userError "source Boundary rejected")
  let .ok after := DirectBoundary.readBoundary target | throw (IO.userError "target Boundary rejected")
  for page in [4096,16384,65536] do
    let left := before.image.programs.filterMap
      (contribution page before.image.header.phoff.val before.image.header.phnum.val)
    let right := after.image.programs.filterMap
      (contribution page after.image.header.phoff.val after.image.header.phnum.val)
    IO.println (Lean.Json.mkObj [("page",Lean.toJson page),
      ("source",describe page before.image),("target",describe page after.image),
      ("sameContributions",Lean.toJson (left == right)),
      ("certifiedSelection",result ((certify page
        before.image.header.phoff.val before.image.header.phnum.val
        after.image.header.phoff.val after.image.header.phnum.val
        before.image.programs after.image.programs).map Subtype.val))]).compress
end ElfDenotation.GlibcPHTObserver

def main := ElfDenotation.GlibcPHTObserver.main
