import DirectRights
import ImportAcquisition
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion DirectRelocations I386Relocations
open ImportPlacement CLI
namespace PrefixFamily

theorem all_supplied {P : α → Prop} (xs : List α) (f : ∀ x ∈ xs, Except String (PLift (P x)))
    (good : ∀ x (h : x∈xs), ∃ pf, f x h=.ok pf) :
    ∃ pf, allIn xs f=.ok pf := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons x tail ih =>
    obtain ⟨xv,xe⟩ := good x (by simp)
    obtain ⟨tv,te⟩ := ih (fun y h => f y (List.mem_cons_of_mem _ h))
      (fun y h => good y (List.mem_cons_of_mem _ h))
    unfold allIn; simp only [xe,te,bind,Except.bind]
    exact ⟨_,rfl⟩

theorem coordinate (rows : Rows) (k val : Nat) (h : coord rows k=.ok (some val))
    (why empty : String) : dynamicValue rows k why empty=.ok val := by
  unfold coord at h; unfold dynamicValue
  generalize ee : rows.filter (·.1==k)=rs at *
  cases rs with | mk lst =>
    cases lst with
    | nil => change Except.ok none = Except.ok (some val) at h; cases h
    | cons x xs =>
      obtain ⟨i,j⟩ := x
      cases xs with
      | nil => injection h with e; cases e; rfl
      | cons y ys => contradiction

theorem importTables {v : View} {b : ByteArray} (read : Reading v b pages) (r : Pair)
    (selected : r.Selected rows) (word : v.format.word=4)
    (plain : r.plain.size≠0 ∧ r.plain.size%8=0 ∧ r.jumps.size≠0 ∧ r.jumps.size%8=0)
    (ra : ∃ x,read r.rel r.plain.size=.ok x ∧ x.val=r.plain)
    (rb : ∃ x,read r.plt r.jumps.size=.ok x ∧ x.val=r.jumps) :
    ∃ x,tablesAt v b pages rows read=.ok x ∧ x.val=r.sampled.map (fun t => i386ImportUses v.format t.1) := by
  obtain ⟨⟨a,ha⟩,rd,ea⟩ := ra; change a=r.plain at ea; subst a
  obtain ⟨⟨c,hc⟩,rc,ec⟩ := rb; change c=r.jumps at ec; subst c
  have s17 := selected (17,some r.rel) (by simp [Pair.coordinates])
  have s18 := selected (18,some r.plain.size) (by simp [Pair.coordinates])
  have s23 := selected (23,some r.plt) (by simp [Pair.coordinates])
  have s2 := selected (2,some r.jumps.size) (by simp [Pair.coordinates])
  unfold tablesAt
  simp only [s23,Option.isNone_some,Bool.false_eq_true,if_false,coordinate _ _ _ s17,
    coordinate _ _ _ s18,coordinate _ _ _ s23,coordinate _ _ _ s2,rd,rc,bind,Except.bind]
  have trans (k : Nat × Option Nat) (hk : k∈r.coordinates) :
      ∃ w, (do let ⟨x,h⟩ ← getRead (coord rows k.1); let ⟨e⟩ ← demand (x=k.2) "unsupported relocation coordinates"; return PLift.up (e ▸ h))=.ok w := by
    simp only [read_ok (selected k hk),granted (Eq.refl _),bind,Except.bind,pure,Except.pure]
    exact ⟨⟨selected k hk⟩,True.intro⟩
  obtain ⟨ok,he⟩ := all_supplied r.coordinates _ trans
  erw [he]
  simp (disch := exact ⟨rfl,rfl,word,plain⟩) only [granted]
  exact ⟨_,rfl,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.importTables
