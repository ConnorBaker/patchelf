import Init.Data.ByteArray.Lemmas
import Init.Data.Array.Find

namespace Editor.StringPool

/-- Read from an arbitrary offset through the first NUL, including suffix and empty names. -/
def lookup (pool : ByteArray) (i : Nat) : Except String ByteArray :=
  let suffix := pool.data.extract i pool.size
  match suffix.findIdx? (· == 0) with
  | some k => .ok ⟨suffix.extract 0 k⟩
  | none => .error "invalid string-table reference"

private theorem extractTail (a b : Array α) (i : Nat) (bound : i ≤ a.size) :
    (a ++ b).extract i (a ++ b).size = a.extract i a.size ++ b := by
  rw [Array.extract_append]
  simp only [Array.size_append,Nat.sub_eq_zero_of_le bound,Nat.add_sub_cancel_left,
    Array.extract_size]
  congr 1
  rw [Array.extract_eq_extract_right]; omega

theorem retained (pool tail : ByteArray) {i name} (old : lookup pool i = .ok name) :
    lookup (pool ++ tail) i = .ok name := by
  dsimp only [lookup] at *
  cases hk : (pool.data.extract i pool.size).findIdx? (· == 0) with
  | none => rw [hk] at old; contradiction
  | some k =>
    rw [hk] at old
    have lt := (Array.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hi : i ≤ pool.data.size := by simp only [Array.size_extract,ByteArray.size] at lt; omega
    rw [ByteArray.data_append,show (pool ++ tail).size = (pool.data ++ tail.data).size by simp,
      extractTail _ _ _ hi, Array.findIdx?_append]
    rw [show pool.data.size = pool.size by rfl, hk]
    simp only [Option.some_or]
    rw [Array.extract_append]
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_sub,Array.extract_zero,Array.append_empty]
    exact old

theorem allocated (pool name : ByteArray) (clean : 0 ∉ name.data) :
    lookup (pool ++ name.push 0) pool.size = .ok name := by
  have absent : name.data.findIdx? (· == 0) = none := Array.findIdx?_eq_none_iff.mpr (by
    intro x hx; simpa using fun e : x = 0 => clean (e ▸ hx))
  dsimp only [lookup]
  rw [ByteArray.data_append,show (pool ++ name.push 0).size = (pool.data ++ (name.push 0).data).size by simp,
    extractTail _ _ pool.size (Nat.le_refl _)]
  simp only [ByteArray.size, Array.extract_size_left, Array.empty_append, ByteArray.push,
    Array.findIdx?_push, absent, beq_self_eq_true, if_true, Option.none_or]
  congr 2
  rw [Array.extract_push_of_le (Nat.le_refl _), Array.extract_size]

/-- A chosen index reads the requested string; all previously assigned indices remain valid. -/
structure Choice (base name : ByteArray) where
  bytes : ByteArray
  index : Nat
  grows : ∃ tail, bytes = base ++ tail
  reads : lookup bytes index = .ok name

private def atIndex (pool name : ByteArray) (i : Nat) : Option { k // lookup pool k = .ok name } :=
  match h : lookup pool i with
  | .ok actual => if eq : actual = name then some ⟨i,h.trans (congrArg Except.ok eq)⟩ else none
  | .error _ => none

private def stored (pool name : ByteArray) (added : Option Nat := none) : Option { i // lookup pool i = .ok name } := Id.run do
  let first := name[0]?.getD 0
  for i in [added.getD 0:pool.size-name.size] do
    if added.all (fun start => i == start || pool[i-1]? == some 0) && pool[i]? == some first && pool[i+name.size]? == some 0 &&
        pool.extract i (i+name.size) == name then
      if let some hit := atIndex pool name i then return some hit
  return none

/-- Prefer the current index, then an existing spelling or suffix, then append, or require a fresh entry for a consumer of the numeric operand. -/
def internAt (pool : ByteArray) (index : Nat) (name : ByteArray) (clean : 0 ∉ name.data) (fresh := false) (added : Option Nat := none) : Choice pool name :=
  match (if fresh then none else match added with
    | some _ => stored pool name added <|> atIndex pool name index
    | none => atIndex pool name index <|> stored pool name) with
  | some ⟨i,h⟩ => ⟨pool,i,⟨.empty,ByteArray.append_empty.symm⟩,h⟩
  | none => ⟨pool ++ name.push 0,pool.size,⟨_,rfl⟩,allocated pool name clean⟩

theorem internAt_of_read {pool index name} (clean : 0 ∉ name.data) (old : lookup pool index = .ok name) :
    internAt pool index name clean = ⟨pool,index,⟨.empty,ByteArray.append_empty.symm⟩,old⟩ := by
  have hit : atIndex pool name index = some ⟨index,old⟩ := by
    unfold atIndex
    split <;> rename_i h <;> rw [old] at h
    · cases h; simp
    · contradiction
  simp [internAt,hit]

/-- Physical bytes before the first protected suffix. The old NUL is supplied
    by the suffix; it may serve an equal-length replacement of a private slot. -/
private def fillPrefix (old new : ByteArray) (n : Nat) : ByteArray :=
  let text := if new.size < n then new.push 0 else
    if n = old.size ∧ new.size = n then new else ByteArray.empty
  text ++ ByteArray.mk (Array.replicate (n-text.size) 88)

private theorem fillPrefix_size (old new : ByteArray) (n : Nat) : (fillPrefix old new n).size = n := by
  have pad (m : Nat) : (ByteArray.mk (Array.replicate m 88)).size = m := Array.size_replicate
  simp only [fillPrefix]
  split
  · simp only [ByteArray.size_append,pad,ByteArray.size_push]; omega
  · split
    · rename_i h; simp only [ByteArray.size_append,pad,h.2,Nat.sub_self,Nat.add_zero]
    · simp only [ByteArray.size_append,pad,ByteArray.size_empty,Nat.sub_zero,Nat.zero_add]

def fillPath (old new : ByteArray) (free := old.size) : ByteArray :=
  let n := min free old.size
  fillPrefix old new n ++ (old.extract n old.size).push 0

@[simp] theorem fillPath_size (old new : ByteArray) (free : Nat) :
    (fillPath old new free).size = old.size + 1 := by
  simp [fillPath,fillPrefix_size]; omega

theorem fillPath_reads (pre old new post : ByteArray) (free : Nat)
    (fits : new.size < min free old.size ∨ old.size ≤ free ∧ new.size = old.size)
    (clean : 0 ∉ new.data) : lookup (pre ++ fillPath old new free ++ post) pre.size = .ok new := by
  rcases fits with lt | ⟨all,eq⟩
  · simp only [fillPath,fillPrefix,lt,if_true]
    rw [← ByteArray.append_assoc,← ByteArray.append_assoc]
    exact retained _ _ (retained _ _ (retained _ _ (allocated _ _ clean)))
  · have wire : new ++ ByteArray.empty.push 0 = new.push 0 := by
      ext1; simp only [ByteArray.data_append, ByteArray.data_push, ByteArray.data_empty, Array.append_push, Array.append_empty]
    have empty : ByteArray.mk #[] = ByteArray.empty := rfl
    simpa [fillPath,fillPrefix,Nat.min_eq_right all,eq,empty,wire] using
      retained (pre ++ new.push 0) post (allocated _ _ clean)

/-- ByteArray.copySlice is the operation used to emit a write to a file or a pool. -/
theorem fillPath_copy (pre old new post : ByteArray) (free : Nat) :
    (fillPath old new free).copySlice 0 (pre ++ old.push 0 ++ post) pre.size (fillPath old new free).size =
      pre ++ fillPath old new free ++ post := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_data, Nat.sub_zero, Nat.min_self, Nat.zero_add]
  have left : (pre ++ old.push 0 ++ post).extract 0 pre.size = pre := by
    rw [ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_left rfl
  have right : (pre ++ old.push 0 ++ post).extract (pre.size + (fillPath old new free).size)
      (pre ++ old.push 0 ++ post).size = post := ByteArray.extract_append_eq_right (by simp) (by simp)
  rw [left, right, ByteArray.extract_zero_size]

theorem lookup_shift (pre rest : ByteArray) (i : Nat) :
    lookup (pre ++ rest) (pre.size+i) = lookup rest i := by
  simp only [lookup,← ByteArray.data_extract,ByteArray.size_append,ByteArray.extract_append_size_add]

private theorem suffix_at (pre old post : ByteArray) (free k : Nat) :
    let n := min free old.size
    lookup (pre ++ old.push 0 ++ post) (pre.size+n+k) =
      lookup ((old.extract n old.size).push 0 ++ post) k := by
  dsimp only
  let n := min free old.size
  have hn : n ≤ old.size := Nat.min_le_right ..
  have cut : old.extract 0 n ++ old.extract n old.size = old := by simp [Nat.max_eq_right hn]
  have split : old.extract 0 n ++ (old.extract n old.size).push 0 = old.push 0 := by
    ext1; simpa only [ByteArray.data_push,ByteArray.data_append,Array.append_push]
      using congrArg (fun a : ByteArray => a.data.push 0) cut
  rw [← split,← ByteArray.append_assoc,ByteArray.append_assoc (a := pre ++ old.extract 0 n)]
  simpa [n,ByteArray.size_extract] using lookup_shift (pre ++ old.extract 0 n)
    ((old.extract n old.size).push 0 ++ post) k

/-- A fitting request keeps the physical index and never grows its pool. All reads
    in the original prefix and from the first protected suffix onward survive. -/
theorem fitting (pre old new post : ByteArray) (free : Nat)
    (fits : new.size < min free old.size ∨ old.size ≤ free ∧ new.size = old.size)
    (clean : 0 ∉ new.data) :
    let n := min free old.size
    let src := pre ++ old.push 0 ++ post
    let replacement := fillPath old new free
    let out := replacement.copySlice 0 src pre.size replacement.size
    let chosen := internAt out pre.size new clean
    (chosen.bytes = out ∧ chosen.index = pre.size) ∧
      (∀ j name, lookup pre j = .ok name → lookup out j = .ok name) ∧
      (∀ k, lookup out (pre.size+n+k) = lookup src (pre.size+n+k)) := by
  dsimp only
  rw [fillPath_copy]
  refine ⟨?_,fun _ _ before => retained _ _ (retained _ _ before),?_⟩
  · rw [internAt_of_read clean (fillPath_reads _ _ _ _ _ fits clean)]; exact ⟨rfl,rfl⟩
  · intro k
    rw [suffix_at]
    simp only [fillPath, ← ByteArray.append_assoc]
    rw [ByteArray.append_assoc (a := pre ++ fillPrefix old new (min free old.size))]
    simpa [fillPrefix_size] using lookup_shift (pre ++ fillPrefix old new (min free old.size))
      ((old.extract (min free old.size) old.size).push 0 ++ post) k

end Editor.StringPool
