import ElfTheory.Coordinates
import Init.Data.ByteArray.Lemmas

namespace ElfTheory.Coordinates

/-- Apply each coordinate assignment once. Earlier assignments take precedence. -/
def emit (src : ByteArray) (q : Request Nat UInt8) : ByteArray :=
  q.foldr (fun (p,v) dst => p.elim (fun i => dst.set! i v) (fun _ => dst)) src

@[simp] theorem size_emit (src : ByteArray) (q : Request Nat UInt8) : (emit src q).size = src.size := by
  induction q with
  | nil => rfl
  | cons d ds ih => rcases d with ⟨i | k,v⟩ <;> simpa [emit] using ih

theorem byte_emit (src : ByteArray) (q : Request Nat UInt8) (i : Nat) (h : i < src.size) :
    (emit src q)[i]?.getD 0 = update q (fun j => src[j]?.getD 0) i := by
  induction q with
  | nil => rfl
  | cons d ds ih =>
    have hi : i < (emit src ds).size := by simpa using h
    rcases d with ⟨j | k,v⟩
    · change ((emit src ds).set! j v)[i]?.getD 0 = _
      have hj : i < ((emit src ds).set! j v).size := by simpa using h
      rw [getElem?_pos ((emit src ds).set! j v) i hj, Option.getD_some]
      rw [getElem?_pos (emit src ds) i hi, Option.getD_some] at ih
      by_cases eq : j = i
      · subst j
        rw [ByteArray.getElem_set!_self _ _ _ hi]
        simp [update,Sum.getLeft?]
      · rw [ByteArray.getElem_set!_ne _ _ _ _ eq hi]
        simpa [update,Sum.getLeft?,eq] using ih
    · simpa [emit,update,Sum.getLeft?] using ih

theorem emit_eq_ofFn (src : ByteArray) (q : Request Nat UInt8) :
    emit src q = ⟨Array.ofFn fun i : Fin src.size => update q (fun j => src[j]?.getD 0) i.val⟩ := by
  apply ByteArray.ext_getElem ((size_emit src q).trans Array.size_ofFn.symm)
  intro i hi _
  have h : i < src.size := by simpa using hi
  have b := byte_emit src q i h
  rw [getElem?_pos (emit src q) i hi,Option.getD_some] at b
  change _ = (Array.ofFn _)[i]
  rw [b]
  symm
  exact Array.getElem_ofFn (h := by simpa using h)

end ElfTheory.Coordinates
