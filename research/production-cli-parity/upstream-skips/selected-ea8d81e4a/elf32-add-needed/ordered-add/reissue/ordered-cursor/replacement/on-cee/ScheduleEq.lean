module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf Elf ClassView StoredNeeded
namespace CursorProvider
def agreesOn (src : ByteArray) (a b : Words) : Prop :=
  ∀ w ∈ a, ∀ j : Fin w.2.size, (assigned b (w.1.pos+j)).getD (src[w.1.pos+j]?.getD 0) = w.2[j]
instance : Decidable (agreesOn src a b) := by unfold agreesOn; infer_instance

private theorem hit (h : assigned a i = some v) (ag : agreesOn src a b) :
    (assigned b i).getD (src[i]?.getD 0) = v := by
  obtain ⟨⟨s,bs⟩,mem,atI⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at atI
  split at atI
  next lo =>
    obtain ⟨ok,eq⟩ := getElem?_eq_some_iff.mp atI
    simpa [Nat.add_sub_of_le lo,eq] using ag (s,bs) mem ⟨i-s.pos,ok⟩
  next => contradiction

theorem sameWrites (h : agreesOn src a b) (k : agreesOn src b a) :
    emit src a = emit src b := by
  apply ByteArray.ext_getElem (by simp)
  intro i hi _
  have old : i<src.size := by simpa using hi
  rw [StoredNeeded.at_emit old,StoredNeeded.at_emit old]
  cases ha : assigned a i with
  | some v => simpa [old] using (hit ha h).symm
  | none =>
    cases hb : assigned b i with
    | none => rfl
    | some u => simpa [ha,old] using hit hb k
end CursorProvider
