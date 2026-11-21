import ImageLaw
open Patchelf Elf ClassView
namespace Fields
theorem raw_appended_path (pool raw : ByteArray) (safe : StringTable.NoNullBytes raw) :
    (StringTable.mk (pool ++ raw.push 0)).lookup pool.size = some raw := by
  have size : (pool ++ raw.push 0).size = pool.size + raw.size + 1 := by
    simp [ByteArray.size_push, Nat.add_assoc]
  unfold StringTable.lookup
  rw [if_neg (by change ¬ (pool ++ raw.push 0).size ≤ pool.size; omega)]
  change StringTable.findNullFrom (pool ++ raw.push 0) pool.size pool.size = some raw
  rw [StringTable.findNullFrom_of_runway _ _ (pool.size + raw.size) ?_ ?_ _ (by omega) (by omega)]
  · congr 1
    rw [ByteArray.extract_append]
    rw [ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right ..), ByteArray.empty_append]
    have push : raw.push 0 = raw ++ ⟨#[0]⟩ := ByteArray.ext (by simp only [ByteArray.data_push, ByteArray.data_append, Array.push_eq_append])
    simp only [Nat.sub_self, Nat.add_sub_cancel_left,push]
    exact ByteArray.extract_append_eq_left rfl
  · refine ⟨by omega, ?_⟩
    rw [ByteArray.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact Array.getElem_push_eq
  · intro j lo hi
    refine ⟨by omega, ?_⟩
    rw [ByteArray.getElem_append_right lo]
    have bound : j - pool.size < raw.size := by omega
    change (raw.data.push 0)[j - pool.size]'(by simpa only [Array.size_push, Nat.lt_succ_iff] using (Nat.le_of_lt bound)) ≠ 0
    rw [Array.getElem_push_lt bound]
    exact safe ⟨_,bound⟩

abbrev Ref := Nat × ByteArray
abbrev Row := Nat × Nat

def sourceName (pool text : ByteArray) (ix : Nat) :=
  if ix=pool.size then some text else (StringTable.mk pool).lookup ix

def sourceRefs (pool text : ByteArray) (rows : Array Row) :=
  rows.filterMapM (m := Except String) fun r => do
    unless stringRefTag r.1 do return none
    let some b := sourceName pool text r.2 | throw "missing original name"
    return some (r.1,b)

theorem source_refs (old text : ByteArray) (rs : Array Row)
    (safe : StringTable.NoNullBytes text) (seen : sourceRefs old text rs=.ok names) :
    refStrings (old++text.push 0) rs=.ok names := by
  let a := fun (r : Row) => (do
    unless stringRefTag r.1 do return none
    let some b := sourceName old text r.2 | throw "missing original name"
    return some (r.1,b) : Except String (Option Ref))
  let b := fun (r : Row) => if stringRefTag r.1 then some <$> readRef (old++text.push 0) r else pure none
  have step (r : Row) (n : Option Ref) (h : a r=.ok n) : b r=.ok n := by
    by_cases yes : stringRefTag r.1=true
    · cases e : sourceName old text r.2 with
      | none => simp [a,yes,e] at h
      | some val =>
        have lookup : (StringTable.mk (old++text.push 0)).lookup r.2=some val := by
          unfold sourceName at e
          split at e
          · rename_i eq; cases e; rw [eq]; exact raw_appended_path _ _ safe
          · exact retained_pool_read _ _ _ _ e
        simpa [a,b,yes,e,readRef,lookup,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] using h
    · simpa [a,b,yes] using h
  cases rs with | mk xs =>
    simp only [sourceRefs,refStrings,List.filterMapM_toArray] at seen ⊢
    change List.toArray <$> xs.filterMapM a = _ at seen
    change List.toArray <$> xs.filterMapM b = _
    generalize h : xs.filterMapM a = result at seen
    cases result with
    | error => cases seen
    | ok ns =>
      change Except.ok ns.toArray = _ at seen
      cases seen
      suffices xs.filterMapM b=.ok ns by rw [this]; rfl
      induction xs generalizing ns with
      | nil => exact h
      | cons hd tl ih =>
        rw [List.filterMapM_cons] at h ⊢
        cases x : a hd with
        | error => rw [x] at h; cases h
        | ok n =>
          rw [step hd n x]
          cases t : tl.filterMapM a with
          | error => rw [x] at h; cases n <;> simp [bind,Except.bind,t] at h
          | ok ts => rw [x] at h; cases n <;> simpa [bind,Except.bind,t,Functor.map,Except.map,ih _ t] using h
end Fields
