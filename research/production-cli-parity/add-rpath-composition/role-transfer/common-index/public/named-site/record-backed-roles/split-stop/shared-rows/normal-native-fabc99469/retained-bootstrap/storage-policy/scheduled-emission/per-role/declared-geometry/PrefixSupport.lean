import Patchelf.Elf.Validate

open Patchelf.Elf
namespace PrefixSupport

/-- Half-open file extent. Empty and unbacked declarations require no bytes. -/
abbrev Extent := Nat × Nat
def extent (s : SectionHeader) : Extent :=
  if s.type = Layout.ShType.SHT_NOBITS ∨ s.type = Layout.ShType.SHT_NULL ∨ s.size.val = 0 then (0,0)
  else (s.offset.val,s.offset.val+s.size.val)
def apart (a b : Extent) : Prop := min a.2 b.2 ≤ max a.1 b.1
private theorem sub {a b c : Extent} (h : apart a b) (lo : a.1 ≤ c.1) (hi : c.2 ≤ a.2) : apart c b := by
  unfold apart at *
  omega
private theorem comm {a b : Extent} (h : apart a b) : apart b a := by
  simpa [apart,Nat.min_comm,Nat.max_comm] using h
instance (a b : Extent) : Decidable (apart a b) := by unfold apart; infer_instance

theorem pair (a b : SectionHeader) : apart (extent a) (extent b) ↔
    a.type = Layout.ShType.SHT_NOBITS ∨ b.type = Layout.ShType.SHT_NOBITS ∨
    a.type = Layout.ShType.SHT_NULL ∨ b.type = Layout.ShType.SHT_NULL ∨
    min (a.offset.val+a.size.val) (b.offset.val+b.size.val) ≤ max a.offset.val b.offset.val := by
  unfold apart extent
  by_cases ah : a.type = Layout.ShType.SHT_NOBITS <;> by_cases az : a.type = Layout.ShType.SHT_NULL <;>
    by_cases bh : b.type = Layout.ShType.SHT_NOBITS <;> by_cases bz : b.type = Layout.ShType.SHT_NULL <;>
    simp only [ah,az,bh,bz,or_true,true_or,false_or,if_true] <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem withTable (a : SectionHeader) (lo hi : Nat) : apart (lo,hi) (extent a) ↔
    a.type = Layout.ShType.SHT_NOBITS ∨ a.type = Layout.ShType.SHT_NULL ∨
    min hi (a.offset.val+a.size.val) ≤ max lo a.offset.val := by
  unfold apart extent
  by_cases ah : a.type = Layout.ShType.SHT_NOBITS <;> by_cases az : a.type = Layout.ShType.SHT_NULL <;>
    simp [ah,az] <;> (try split) <;> simp_all <;> omega

def replace (d s lo mid hi i : Nat) (old : Extent) : Extent :=
  if i=d then (lo,mid) else if i=s then (mid,hi) else old

/-- An existing collection of declared reads can be moved to the two halves of a vacant
    interval while every other file extent, including the section directory, is retained. -/
theorem relocated {old new : Array SectionHeader} {d s lo mid hi size : Nat} {h : ElfHeader}
    (len : new.size = old.size)
    (shape : ∀ i (j : i < new.size), extent new[i] =
      replace d s lo mid hi i (extent (old[i]'(by omega))))
    (ordered : lo ≤ mid ∧ mid ≤ hi) (fits : hi ≤ size)
    (prior : declaredSectionsDisjoint old ∧ declaredTableDisjoint h old)
    (back : ∀ i (j : i < old.size), (extent old[i]).2 ≤ size)
    (free : ∀ i (j : i < old.size), apart (lo,hi) (extent old[i]))
    (dir : apart (h.shoff.val,h.shoff.val + old.size * Layout.shdrSize) (lo,hi)) :
    declaredSectionsDisjoint new ∧ declaredTableDisjoint h new ∧
      ∀ i (j : i < new.size), (extent new[i]).2 ≤ size := by
  rcases prior with ⟨prior,table⟩
  refine ⟨?_,?_,?_⟩
  · intro i ii k kk ne
    apply (pair _ _).mp
    rw [shape i ii,shape k kk]
    have same := (pair _ _).mpr (prior i (by omega) k (by omega) ne)
    have fi := free i (by omega)
    have fk := free k (by omega)
    have left (x : Extent) (f : apart (lo,hi) x) : apart (lo,mid) x := sub f (Nat.le_refl _) ordered.2
    have right (x : Extent) (f : apart (lo,hi) x) : apart (mid,hi) x := sub f ordered.1 (Nat.le_refl _)
    have halves : apart (lo,mid) (mid,hi) := by unfold apart; simp; omega
    have := left _ fk
    have := right _ fk
    have := comm (left _ fi)
    have := comm (right _ fi)
    have := comm halves
    grind only [replace]
  · intro i ii
    apply (withTable _ _ _).mp
    rw [shape i ii,len]
    have same := (withTable _ _ _).mpr (table i (by omega))
    unfold apart at *
    unfold replace
    split <;> (try split) <;> simp_all <;> omega
  · intro i ii
    rw [shape i ii]
    have oldFits := back i (by omega)
    unfold replace
    split <;> (try split) <;> simp_all <;> omega

end PrefixSupport
