import Occurrences
namespace Patchelf.Research.VerdefPath
open Elf ClassView

def stringTag (tag : Nat) := tag == 1 || tag == 14 || tag == 15 || tag == 29

def editedRef (tag : Nat) (text : ByteArray) (item : Nat × ByteArray) :=
  (item.1,if item.1 == tag then text else item.2)

/-- Every unchanged row still names its original string; the elected tag reads
    the replacement. The output keeps occurrence order, including duplicates. -/
theorem references_after {old fresh : ByteArray} {rows : Array (Nat × Nat)}
    {refs : Array (Nat × ByteArray)} (tag : Nat) (text : ByteArray)
    (read : refStrings old rows = .ok refs)
    (fields : ∀ (row : Nat × Nat), row ∈ rows → stringTag row.1 → ∀ name,
      (StringTable.mk old).lookup row.2 = some name →
      (StringTable.mk fresh).lookup row.2 = some (if row.1 == tag then text else name)) :
    refStrings fresh rows = .ok (refs.map (editedRef tag text)) := by
  let step : ByteArray → Nat × Nat → Array (Nat × ByteArray) → Except String (ForInStep (Array (Nat × ByteArray))) := fun (b : ByteArray) (r : Nat × Nat) (acc : Array (Nat × ByteArray)) => do
    if stringTag r.1 then
      let some s := (StringTable.mk b).lookup r.2 | throw "invalid dynamic string"
      pure (.yield (acc.push (r.1,s)) : ForInStep _)
    else pure (.yield acc)
  have lift (b : ByteArray) : refStrings b rows = forIn rows.toList #[] (m := Except String) (step b) := by
    unfold refStrings
    simp only [bind_pure]
    rw [←Array.forIn_toList]
    congr 1
  rw [lift] at read ⊢
  have loop (xs : List (Nat × Nat)) (members : ∀ x ∈ xs, x ∈ rows) (acc final : Array (Nat × ByteArray))
      (seen : forIn xs acc (m := Except String) (step old) = .ok final) :
      forIn xs (acc.map (editedRef tag text)) (m := Except String) (step fresh) =
        .ok (final.map (editedRef tag text)) := by
    induction xs generalizing acc final with
    | nil =>
      have eq : acc = final := Except.ok.inj seen
      rw [eq]; rfl
    | cons r xs next =>
      rw [List.forIn_cons] at seen ⊢
      have tail := fun j hj => members j (List.mem_cons_of_mem _ hj)
      by_cases p : stringTag r.1 = true
      · cases h : (StringTable.mk old).lookup r.2 with
        | none =>
          simp [step,p,h,bind,Except.bind,throw] at seen
        | some name =>
          have n := fields r (members r (by simp)) p name h
          simp only [step,p,ite_true,h,pure_bind] at seen
          simp only [step,p,ite_true,n,pure_bind]
          simpa only [Array.map_push,editedRef] using next tail _ _ seen
      · simp only [step,p] at seen ⊢
        exact next tail _ _ seen
  simpa only [Array.map_empty] using loop rows.toList (by simp) #[] refs read

/-- Use bytes underlying the elected target string and its first NUL to read it
    from the selected output pool. All coordinates are file offsets until the final projection. -/
theorem changed_lookup {out text : ByteArray} (pool : Span) (start : Nat)
    (inside : pool.pos+pool.len ≤ out.size) (room : start+text.size < pool.len)
    (safe : StringTable.NoNullBytes text)
    (spells : ∀ j, j < text.size → out[pool.pos+start+j]? = text[j]?)
    (nul : out[pool.pos+start+text.size]? = some 0) :
    (StringTable.mk (pool.bytes out)).lookup start = some text := by
  let b := pool.bytes out
  have sz : b.size = pool.len := by simp only [b,Span.bytes,ByteArray.size_extract]; omega
  have room' : start+text.size < b.size := by omega
  have same (j : Nat) (h : j < text.size) : b[start+j]? = text[j]? := by
    rw [pool_byte pool inside _ (by omega),←Nat.add_assoc]; exact spells j h
  have end_ : b[start+text.size]? = some 0 := by
    rw [pool_byte pool inside _ room,←Nat.add_assoc]; exact nul
  have run (j : Nat) (lo : start ≤ j) (hi : j < start+text.size) :
      ∃ h : j < b.size, b[j]'h ≠ 0 := by
    have valid : j-start < text.size := by omega
    have e := same (j-start) valid
    rw [show start+(j-start) = j by omega] at e
    have ok : j < b.size := by omega
    simp only [getElem?_pos b j ok,getElem?_pos text (j-start) valid,Option.some.injEq] at e
    exact ⟨ok,e ▸ safe ⟨j-start,valid⟩⟩
  have eq : b.extract start (start+text.size) = text := by
    apply ByteArray.ext_getElem
    · simp only [ByteArray.size_extract]; omega
    · intro i _ h
      have e := same i h
      simpa [ByteArray.getElem_extract,show start+i < b.size by omega,h] using e
  change (StringTable.mk b).lookup start = some text
  rw [StringTable.lookup,if_neg (show ¬start ≥ b.size by omega)]
  exact (StringTable.findNullFrom_of_runway b start (start+text.size)
    ⟨room',by simpa [room'] using end_⟩ run start (by omega) (by omega)).trans (congrArg some eq)

end Patchelf.Research.VerdefPath
