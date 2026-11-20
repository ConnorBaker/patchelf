import AbsentPair
open Patchelf.Elf ClassView StoredNeeded CacheFitImage.TwoMode Patchelf.Research.Soname
namespace PlainVersions
def noSlots (s : PathNameSource) := s.worlds.all fun w => w.2.all fun r => !r.rows.any (·.1 == 0x6ffffff0)
theorem slotFacts (h : noSlots s=true) (w) (hw : w ∈ s.worlds) (r) (hr : r ∈ w.2) :
    r.rows.any (·.1 == 0x6ffffff0) = false := by
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (List.all_eq_true.mp h w hw) r hr

theorem absentFacts (s : PathNameSource) : noNeed s=true ↔
    ∀ w ∈ s.worlds, ∀ r ∈ w.2, r.rows.any (·.1 == 0x6ffffffe)=false := by
  simp only [noNeed,needRows,List.all_map,List.all_eq_true,Function.comp_apply,Array.isEmpty_iff,
    Array.filter_eq_empty_iff,Array.any_eq_false']

structure Original (q : FullOutput force src text pe dest files) (s : PathNameSource) : Prop where
  header : Licensed src q.b.x.val [⟨40,8⟩]
  sections : NoSections s.view
  needs : noNeed s=true
  slots : noSlots s=true

def original (q : FullOutput force src text pe dest files) (s : PathNameSource) : Except String (PLift (Original q s)) := do
  let ⟨h⟩ ← demand (Licensed src q.b.x.val [⟨40,8⟩]) "cache erase changes the section-table offset"
  let ⟨flags⟩ ← demand (s.view.sections.all (fun sec => sec.kind != 0x6ffffffe) = true ∧
    noNeed s=true ∧ noSlots s=true) "original has version requirements or slots"
  return ⟨h,fun a ha => by obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha; simpa using (Array.all_eq_true.mp flags.1 i hi),flags.2.1,flags.2.2⟩
end PlainVersions
