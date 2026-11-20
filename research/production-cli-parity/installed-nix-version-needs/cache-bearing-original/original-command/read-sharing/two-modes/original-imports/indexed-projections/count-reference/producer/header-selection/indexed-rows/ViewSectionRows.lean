import HeaderSelection
import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView

def compactSection (s : Slot → Nat) : Section :=
  ⟨s .name,s .kind,⟨s .offset,s .fileSize⟩,s .address,s .link⟩

private theorem pushed {row : Nat → α} (xs : List Nat) (a : Array α)
    (step : Nat → Array α → Except String (ForInStep (Array α)))
    (step_ok : ∀ i acc r, step i acc = .ok r → r = .yield (acc.push (row i)))
    (run : forIn xs a step = .ok out) : out.toList = a.toList ++ xs.map row := by
  induction xs generalizing a with
  | nil => cases run; simp
  | cons i rest ih =>
    rw [List.forIn_cons] at run
    cases h : step i a with
    | error _ => simp [h,bind,Except.bind] at run
    | ok r =>
      rw [step_ok i a r h] at h
      simp only [h,bind,Except.bind] at run
      simpa using ih (a.push (row i)) run

private theorem guarded (p : Prop) [Decidable p] {x : Except String α} {err : String}
    (h : (if p then x else .error err) = .ok v) : x = .ok v := by
  split at h <;> simp_all

theorem sectionRows_indexed {hdr : ByteArray} {size : Nat} {p s}
    (ok : viewTables hdr size p s = .ok v) :
    v.sections.toList = (List.range (v.format.field hdr v.format.header 0 .shnum)).map
      (fun i => compactSection (s v.format (v.shBase i))) := by
  have stride := (section_header_selection ok).2.1
  unfold viewTables at ok
  cases id : identify hdr with
  | error why => simp [id,bind,Except.bind] at ok
  | ok f =>
    simp only [id,bind,Except.bind,pure,Except.pure] at ok
    iterate 8 have ok := guarded _ ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i sections rows
    split at ok <;> try contradiction
    cases ok
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at rows
    dsimp only [View.shBase] at stride ⊢
    rw [← stride]
    apply (pushed (row:=fun i => compactSection (s f (f.field hdr f.header 0 .shoff+i*f.field hdr f.header 0 .shentsize))) _ _ _ (fun i acc r step => ?_) rows).trans
    · simp [Std.Legacy.Range.size,List.range_eq_range']
    · split at step <;> cases step
      rfl

theorem viewTables_section_count {hdr : ByteArray} {size : Nat} {p s}
    (ok : viewTables hdr size p s = .ok v) :
    v.sections.size = v.format.field hdr v.format.header 0 .shnum := by
  simpa using congrArg List.length (sectionRows_indexed ok)

theorem viewTables_section_at {hdr : ByteArray} {size : Nat} {p s}
    (ok : viewTables hdr size p s = .ok v) (j : Fin v.sections.size) :
    v.sections[j] = compactSection (s v.format (v.shBase j.val)) := by
  have h := congrArg (fun l : List Section => l[j.val]?) (sectionRows_indexed ok)
  have inside := Nat.lt_of_lt_of_eq j.isLt (viewTables_section_count ok)
  simpa [List.getElem?_map,List.getElem?_range,inside] using h

end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.viewTables_section_at
