import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

open Editor Header
open private finalWriteAccess from Editor.Dynamic

namespace PageAccess
/-- The two classifications in the released predicate, at a single page size. -/
def prior (ps : Array Entry) (q pos : Nat) (t : Area) (write : Bool) :=
  let rs := ps.filter (·.kind == 0x6474e552)
  let range := fun (p : Entry) => let lo := p.va/q*q; Area.mk lo ((p.va+p.extent)/q*q-lo)
  let mapped := fun accept => filePagesWith ps q accept pos t.pos t.len
  rs.size ≤ 1 && (if write then mapped (fun flags => flags &&& 6 == 6) && rs.all (fun p => !(range p).overlaps t)
    else mapped (fun flags => flags &&& 2 == 0) || rs.any (fun p => (range p).covers t))

abbrev readable (ps : Array Entry) (q pos : Nat) (t : Area) :=
  filePagesWith ps q (fun flags => flags &&& 4 != 0) pos t.pos t.len

theorem access_eq ps q pos t w :
    finalWriteAccess ps q pos t w = (readable ps q pos t && prior ps q pos t w) := by
  simp [finalWriteAccess, readable, prior, Bool.and_assoc, Bool.and_comm]

/-- A common old classification on readable input and output witnesses the new check. -/
theorem uniform_lifts (qs : List Nat) (ps ps' : Array Entry) (pos pos' : Nat) (t t' : Area) (w : Bool)
    (source : ∀ q ∈ qs, readable ps q pos t && prior ps q pos t w)
    (edited : ∀ q ∈ qs, readable ps' q pos' t' && prior ps' q pos' t' w) :
    qs.all (fun q => [true,false].any fun k =>
      finalWriteAccess ps q pos t k && finalWriteAccess ps' q pos' t' k) := by
  apply List.all_eq_true.mpr
  intro q hq
  apply List.any_eq_true.mpr
  exact ⟨w, by cases w <;> decide, by simp [access_eq,source q hq,edited q hq]⟩

private def row (kind pos va len flags : Nat) : Entry := ⟨0,kind,⟨pos,len⟩,va,len,flags,4096,0⟩
private def protect := row 0x6474e552 0 4096 4096 4
private def table : Area := ⟨4096,16⟩

-- These executable controls probe inaccessible bytes and partial protection.
#guard prior #[protect] 4096 0 table false && !finalWriteAccess #[protect] 4096 0 table false
#guard prior #[row 1 0 4096 4096 0] 4096 0 table false &&
    !finalWriteAccess #[row 1 0 4096 4096 0] 4096 0 table false
#guard let ps := #[row 1 0 4096 8192 6,protect]
       ![true,false].any (finalWriteAccess ps 4096 4088 ⟨8184,16⟩)
end PageAccess

open private sourcePages from Editor.Dynamic

def main (args : List String) : IO Unit := do
  for file in args do
    let (_, ps) ← IO.ofExcept <| Section.rows (← IO.FS.readBinFile file) true
    let some d := ps.find? (·.kind == 2) | throw <| IO.userError "missing PT_DYNAMIC"
    for q in sourcePages ps none do
      let access := finalWriteAccess ps q d.file.pos ⟨d.va,d.file.len⟩
      IO.println s!"{q} {access false} {access true}"
