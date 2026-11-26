import Init.Data.ByteArray.Lemmas
import Init.Data.List.Find

namespace Editor.StringPool

/-- Read from an arbitrary offset through its first NUL. -/
def lookup (pool : ByteArray) (i : Nat) : Except String ByteArray :=
  match pool.findIdx? (· == 0) i with
  | some stop => .ok (pool.extract i stop)
  | none => .error "invalid string-table reference"

theorem scan (a : ByteArray) (p : UInt8 → Bool) (i : Nat) :
    a.findIdx? p i = ((a.data.toList.drop i).findIdx? p).map (i + ·) := by
  change ByteArray.findIdx?.loop a p i = _
  fun_induction ByteArray.findIdx?.loop with
  | case1 j hj h => simp [List.drop_eq_getElem_cons (by simpa using hj : j < a.data.toList.length),
      List.findIdx?_cons,← ByteArray.getElem_eq_getElem_data,h]
  | case2 j hj h ih =>
    rw [List.drop_eq_getElem_cons (by simpa using hj : j < a.data.toList.length),List.findIdx?_cons]
    simp [← ByteArray.getElem_eq_getElem_data,h,ih,Option.map_map,Function.comp_def,
      Nat.add_comm,Nat.add_left_comm]
  | case3 j hj =>
    simp [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj : a.data.toList.length ≤ j)]

private def terminated (xs : List UInt8) := (xs.findIdx? (· == 0)).map xs.take
private theorem cons_terminated (x : UInt8) (xs : List UInt8) :
    terminated (x::xs) = if x=0 then some [] else (terminated xs).map (x::·) := by
  by_cases h : x=0 <;> simp [terminated,List.findIdx?_cons,h,Option.map_map,Function.comp_def]

private theorem read_iff (xs n : List UInt8) :
    terminated xs = some n ↔ 0 ∉ n ∧ xs.take (n.length+1) = n ++ [0] := by
  induction n generalizing xs with
  | nil => cases xs with
    | nil => simp [terminated]
    | cons x xs => by_cases h : x=0 <;> simp [cons_terminated,h,Option.map_eq_some_iff]
  | cons n ns ih =>
    cases xs with
    | nil => simp [terminated]
    | cons x xs => by_cases h : x=0 <;>
        simp_all [cons_terminated,List.take_succ_cons,Option.map_eq_some_iff] <;> grind

/-- Invert a successful read by comparing exactly the spelling and its terminator. -/
theorem lookup_iff_wire {src name : ByteArray} {i : Nat} :
    lookup src i = .ok name ↔ 0 ∉ name.data ∧ src.extract i (i+(name.size+1)) = name.push 0 := by
  have eqv := read_iff (src.data.toList.drop i) name.data.toList
  simp only [terminated] at eqv
  simp only [lookup,scan]
  cases h : (src.data.toList.drop i).findIdx? (· == 0) <;>
    simpa [h,ByteArray.ext_iff,← Array.toList_inj,ByteArray.data_extract,ByteArray.data_push,List.extract] using eqv

theorem lookup_wire {src name : ByteArray} {i : Nat} (h : lookup src i = .ok name) :
    i + (name.size + 1) ≤ src.size ∧ src.extract i (i+(name.size+1)) = name.push 0 := by
  have eq := (lookup_iff_wire.mp h).2
  have size := congrArg ByteArray.size eq
  simp [ByteArray.size_extract] at size
  exact ⟨by omega,eq⟩

theorem retained (pool tail : ByteArray) {i name} (old : lookup pool i = .ok name) :
    lookup (pool ++ tail) i = .ok name := by
  obtain ⟨fits,bytes⟩ := lookup_wire old
  exact lookup_iff_wire.mpr ⟨(lookup_iff_wire.mp old).1,by
    simpa [ByteArray.extract_append, Nat.sub_eq_zero_of_le fits, Nat.sub_eq_zero_of_le (by omega : i ≤ pool.size)] using bytes⟩

theorem allocated (pool name : ByteArray) (clean : 0 ∉ name.data) :
    lookup (pool ++ name.push 0) pool.size = .ok name := by
  exact lookup_iff_wire.mpr ⟨clean, ByteArray.extract_append_eq_right rfl (by simp)⟩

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

def stored (pool name : ByteArray) (added : Option Nat := none) : Option { i // lookup pool i = .ok name } := Id.run do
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
  simp only [lookup,scan,ByteArray.data_append,Array.toList_append]
  rw [show pre.size = pre.data.toList.length by rfl, List.drop_length_add_append]
  cases (rest.data.toList.drop i).findIdx? (· == 0) <;> simp [Nat.add_assoc,ByteArray.extract_append_size_add]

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
