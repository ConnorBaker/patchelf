import Mapped
import Editor.Interpreter

namespace Editor.Interpreter
open Header

private def earlier (pre : Array Entry) (seg : Entry) := pre.all fun r =>
  r.kind != 1 || r.va+r.file.len ≤ seg.va

private def agrees (pre : Array Entry) (seg : Entry) := pageSizes.all fun page =>
  !compatible pre page || seg.file.pos%page == seg.va%page

private abbrev LastFacts (pre : Array Entry) (seg p : Entry) :=
  seg.kind = 1 ∧ seg.info &&& 4 = 4 ∧ 0 < p.file.len ∧
      seg.va ≤ p.va ∧ p.va+p.file.len ≤ seg.va+seg.file.len ∧
      p.file.pos = seg.file.pos+(p.va-seg.va) ∧ seg.file.len ≤ seg.extent ∧
      earlier pre seg = true ∧ compatible pre 4096 = true ∧ agrees pre seg = true

private theorem offsetLast {a : Area} {pre : Array Entry} {seg p : Entry}
    (facts : LastFacts pre seg p) :
    mappedOffset (a,pre.push seg) p = .ok p.file.pos := by
  obtain ⟨k,r,pos,low,fit,offset,mem,prior,base,align⟩ := facts
  let eligible := fun l : Entry => l.kind == 1 && l.info &&& 4 == 4 &&
    l.va ≤ p.va && p.va+p.file.len ≤ l.va+l.file.len
  have first : (pre.push seg).find? eligible = some seg := by
    apply Array.find?_eq_some_iff_append.mpr
    refine ⟨by simp [eligible,k,r,low,fit], pre,#[],by simp,?_⟩
    intro l hl
    have h := Array.all_eq_true_iff_forall_mem.mp prior l hl
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    rcases h with ne | ends <;> simp [eligible, *] <;> omega
  have worlds : pageSizes.all (fun q => if compatible (pre.push seg) q then
        filePagesWith (pre.push seg) q (fun flags => flags &&& 4 != 0)
           (seg.file.pos + (p.va-seg.va)) p.va p.file.len else q != 4096) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have qp : 0 < q := by simp [pageSizes] at hq; rcases hq with h|h|h|h|h <;> omega
    have al := List.all_eq_true.mp align q hq
    by_cases c : compatible pre q = true
    · have rem : seg.file.pos%q = seg.va%q := by simpa [c] using al
      have eq : compatible (pre.push seg) q = true := by
        simp [compatible,k,rem] at c ⊢
        exact c
      simp only [eq,↓reduceIte]
      have moved := filePagesWith_insert pre #[] seg q (p.va-seg.va) p.file.len (fun flags => flags &&& 4 != 0)
        qp pos k (by simp [r]) (by omega) mem rem (by simp)
      simpa [Nat.add_sub_of_le low] using moved
    · have eq : compatible (pre.push seg) q = false := by
        unfold compatible at c ⊢
        simp [Bool.eq_false_iff.mpr c]
      have ne : q ≠ 4096 := by rintro rfl; contradiction
      simp [eq,ne]
  dsimp only [eligible] at first
  simp [mappedOffset,first,worlds,pos,offset]; rfl

/-- The last projected LOAD supplies the nominal pointer and the actual effective pages. -/
def mappedLast (t : Table) (p : Entry) : Option (PLift (mappedOffset t p = .ok p.file.pos)) :=
  match last : t.2.back? with
  | none => none
  | some seg =>
    if h : LastFacts t.2.pop seg p then some ⟨by
      obtain ⟨pre,eq⟩ := Array.back?_eq_some_iff.mp last
      have f : LastFacts pre seg p := by simpa [eq] using h
      cases t with
      | mk a ps => simp only at eq; subst ps; exact offsetLast f⟩
    else none
def coherentLast (s : Site) (t : Table) (p : Entry) : Option (PLift (coherent s t p = true)) := do
  let ⟨mapping⟩ ← mappedLast t p
  if h : s.entry.kind = 1 ∧ s.entry.va = p.va ∧ s.entry.file.pos = p.file.pos ∧
      s.entry.file.len = p.file.len ∧ t.2.all (fun r => r.kind != 3 || r.base == p.base) = true then
    return ⟨by obtain ⟨k,v,o,l,u⟩ := h; simp [coherent,k,v,o,l,mapping,u,Except.toOption]⟩
  else none

end Editor.Interpreter
#print axioms Editor.Interpreter.coherentLast
