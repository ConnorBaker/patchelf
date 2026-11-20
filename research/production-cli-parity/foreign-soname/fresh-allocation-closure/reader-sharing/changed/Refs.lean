import RowLaws
import RetainedPoolRead
import Patchelf.Elf.ClassSoname

namespace Patchelf.Research.FreshSoname
open Elf ClassView ProductionInsertion

abbrev Row := Nat × Nat
abbrev Refs := Array (Nat × ByteArray)
def movePool (addr size : Nat) (r : Row) : Row :=
  (r.1,if r.1 == 5 then addr else if r.1 == 10 then size else r.2)

private theorem singleton_frame (pool added : ByteArray) (addr : Nat) (r : Row) (b : Refs)
    (seen : refStrings pool #[r] = .ok b) :
    refStrings (pool ++ added) #[movePool addr (pool ++ added).size r] = .ok b := by
  rcases r with ⟨tag,i⟩
  by_cases selected : stringRefTag tag
  · have apart : (tag == 5) = false ∧ (tag == 10) = false := by
      simp only [stringRefTag,Bool.or_eq_true,beq_iff_eq] at selected
      rcases selected with (((h|h)|h)|h) <;> subst tag <;> decide
    cases h : (StringTable.mk pool).lookup i with
    | none => simp [ref_traverse,readRef,selected,h] at seen; contradiction
    | some s =>
      simpa [ref_traverse,readRef,selected,h,movePool,apart.1,apart.2,
        retained_pool_read pool added i s h] using seen
  · simpa [ref_traverse,selected,movePool] using seen

private theorem frame (pool added : ByteArray) (addr : Nat) (xs : List Row) (b : Refs)
    (seen : refStrings pool xs.toArray = .ok b) :
    refStrings (pool ++ added) (xs.map (movePool addr (pool ++ added).size)).toArray = .ok b := by
  induction xs generalizing b with
  | nil => simpa [ref_traverse] using seen
  | cons x xs ih =>
    rw [List.toArray_cons,refs_append] at seen
    cases h : refStrings pool #[x] <;> cases k : refStrings pool xs.toArray <;>
      simp [h,k,Bind.bind,Except.bind,Pure.pure,Except.pure] at seen
    subst b
    rw [List.map_cons,List.toArray_cons,refs_append,singleton_frame _ added addr _ _ h,ih _ k]
    rfl

/-- The numeric index of the last string reference is measured after filtering raw tags. -/
theorem split_refs (pool text : ByteArray) (addr : Nat) (pre post : List Row) (ls rs before : Refs)
    (old : ByteArray)
    (left : refStrings pool pre.toArray = .ok ls)
    (right : refStrings pool post.toArray = .ok rs)
    (source : before = ls ++ (#[(14,old)] ++ rs))
    (last : lastTag? (Array.range before.size) (fun i => before[i]!.1) 14 = some ls.size)
    (fresh : (StringTable.mk (pool ++ text.push 0)).lookup pool.size = some text) :
    let image := pool ++ text.push 0
    let moved := movePool addr image.size
    refStrings image ((pre.map moved ++ (14,pool.size) :: post.map moved).toArray) =
      .ok (sonameRequest before text) := by
  dsimp only
  have req : sonameRequest before text = ls ++ (#[(14,text)] ++ rs) := by
    simp only [sonameRequest,setLastString?,last,Option.map_some,Option.getD_some]
    rw [source,Array.setIfInBounds_append_right (Nat.le_refl _),Nat.sub_self,
      Array.setIfInBounds_append_left (by exact Nat.zero_lt_succ 0 : 0 < (#[(14,old)] : Refs).size)]
    rfl
  have fl := frame pool (text.push 0) addr pre ls left
  have fr := frame pool (text.push 0) addr post rs right
  rw [req,← List.append_toArray,List.toArray_cons,refs_append,fl,refs_append,fr]
  simp [ref_traverse,readRef,stringRefTag,fresh,Bind.bind,Except.bind,Pure.pure,Except.pure,Functor.map,Except.map]

#print axioms split_refs
end Patchelf.Research.FreshSoname
