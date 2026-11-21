import CacheWrite
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand
namespace CacheMode
private theorem from_ok {x : Except String α} {k : α → Except String β}
    (h : (x >>= k)=.ok b) : ∃ a, x=.ok a ∧ k a=.ok b := by
  cases x with
  | ok a => exact ⟨a,rfl,h⟩
  | error e => contradiction

/-- Actual successful fresh reads for the same schedule that reaches flagFile. -/
theorem certified_reads (ok : certified src text dest force=.ok c) :
    let out := emit src c.val
    src[4]?=some 1 ∧ setClassPath src text force none 4096 false=.ok out ∧
      mipsModePublication src out text (if force then 15 else 29)=.ok () ∧
      ∃ v record roles, view src=.ok v ∧ view out=.ok v ∧
        named v src=.ok record ∧ named v out=.ok record ∧
        roleNotes src=.ok roles ∧ roleNotes out=.ok roles := by
  unfold certified at ok
  obtain ⟨p,_,ok⟩ := from_ok ok
  obtain ⟨record,_,ok⟩ := from_ok ok
  obtain ⟨roles,_,ok⟩ := from_ok ok
  obtain ⟨_,_,ok⟩ := from_ok ok
  cases ok
  exact ⟨p.pure.class_,p.pure.actual,p.published,p.pure.source.v,record.val,roles.val,
    p.pure.source.seen,p.pure.capture.freshView,record.property.1,record.property.2,roles.property⟩
end CacheMode
#print axioms CacheMode.certified_reads
