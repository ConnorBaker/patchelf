import Field
import Init.Data.List.TakeDrop
import Init.Data.List.Sublist
import Init.Data.List.OfFn

/- Bounded NUL-terminated byte observations of authoritative bytes.
   An unterminated byte range is still observable, but completeness is a separate
   length predicate. No text/Unicode or loader lookup meaning is asserted. -/
namespace ElfDenotation

def cstringBytes (bytes : List UInt8) : List UInt8 := bytes.takeWhile (· != 0)

theorem cstringBytes_payload_nul (payload suffix : List UInt8)
    (clean : ∀ b ∈ payload, b ≠ 0) :
    cstringBytes (payload ++ 0 :: suffix) = payload := by
  unfold cstringBytes
  rw [List.takeWhile_append_of_pos (by simpa using clean)]
  simp

theorem cstringBytes_append_of_terminated (initial suffix : List UInt8)
    (terminated : (cstringBytes initial).length < initial.length) :
    cstringBytes (initial ++ suffix) = cstringBytes initial := by
  unfold cstringBytes at *
  rw [List.takeWhile_append]
  rw [ite_eq_right (by omega)]

-- A request supplies bytes directly. This constructs its terminating NUL;
-- there is no independent integer/string serialization algorithm.
def nulTerminated (payload : List UInt8) : Fin (payload.length + 1) → UInt8 := fun i =>
  if h : i.val < payload.length then payload[i.val] else 0

theorem nulTerminated_list (payload : List UInt8) :
    List.ofFn (nulTerminated payload) = payload ++ [0] := by
  rw [List.ofFn_succ_last]
  simp [nulTerminated]

namespace Field
variable {n width other : Nat}

def byteList (f : Field n width) (bytes : Bytes n) := List.ofFn (f.getBytes bytes)
def cstring (f : Field n width) (bytes : Bytes n) := cstringBytes (f.byteList bytes)

theorem byteList_eq_finRange_map (f : Field n width) (bytes : Bytes n) :
    f.byteList bytes = (List.finRange width).map (f.getBytes bytes) := by
  simp [byteList, List.finRange, Function.comp_def]

theorem byteList_write_disjoint (f : Field n width) (g : Field n other)
    {α : Type} (meaning : (Fin width → UInt8) ≃ α) (bytes : Bytes n) (value : α)
    (separate : f.Disjoint g) : g.byteList (f.write meaning bytes value) = g.byteList bytes :=
  congrArg List.ofFn (f.getBytes_write_disjoint g meaning bytes value separate)

theorem cstring_write_disjoint (f : Field n width) (g : Field n other)
    {α : Type} (meaning : (Fin width → UInt8) ≃ α) (bytes : Bytes n) (value : α)
    (separate : f.Disjoint g) : g.cstring (f.write meaning bytes value) = g.cstring bytes :=
  congrArg cstringBytes (f.byteList_write_disjoint g meaning bytes value separate)

-- Growing the same physical view preserves its old bytes as a list prefix.
theorem byteList_prefix (f : Field n width) (g : Field n other) (bytes : Bytes n)
    (same : f.offset = g.offset) (grows : width ≤ other) :
    f.byteList bytes <+: g.byteList bytes := by
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simpa [byteList] using grows, ?_⟩
  intro i bound
  simp only [byteList, List.getElem_ofFn]
  apply congrArg bytes
  apply Fin.ext
  dsimp [getBytes, index]
  omega

theorem cstring_grow (f : Field n width) (g : Field n other) (bytes : Bytes n)
    (same : f.offset = g.offset) (grows : width ≤ other)
    (terminated : (f.cstring bytes).length < (f.byteList bytes).length) :
    g.cstring bytes = f.cstring bytes := by
  obtain ⟨suffix, eq⟩ := f.byteList_prefix g bytes same grows
  unfold cstring
  rw [← eq]
  exact cstringBytes_append_of_terminated _ _ terminated

-- In particular, appending a fresh string into the widened bound cannot alter
-- an old, still-terminated alias whose original bytes are disjoint from the write.
theorem cstring_grow_after_write {written : Nat} (writer : Field n written)
    (old : Field n width) (wide : Field n other) {α : Type}
    (meaning : (Fin written → UInt8) ≃ α) (bytes : Bytes n) (value : α)
    (same : old.offset = wide.offset) (grows : width ≤ other)
    (separate : writer.Disjoint old)
    (terminated : (old.cstring bytes).length < (old.byteList bytes).length) :
    wide.cstring (writer.write meaning bytes value) = old.cstring bytes := by
  have stable := writer.byteList_write_disjoint old meaning bytes value separate
  have stableString := writer.cstring_write_disjoint old meaning bytes value separate
  have term : (old.cstring (writer.write meaning bytes value)).length <
      (old.byteList (writer.write meaning bytes value)).length := by
    rw [stable, stableString]
    exact terminated
  rw [old.cstring_grow wide _ same grows term]
  exact stableString

theorem freshString_after_put (payload : List UInt8) (f : Field n (payload.length + 1))
    (bytes : Bytes n) (clean : ∀ b ∈ payload, b ≠ 0) :
    f.cstring (f.putBytes bytes (nulTerminated payload)) = payload := by
  unfold cstring byteList
  rw [getBytes_putBytes, nulTerminated_list]
  simpa using cstringBytes_payload_nul payload [] clean
end Field

#print axioms cstringBytes_payload_nul
#print axioms cstringBytes_append_of_terminated
#print axioms Field.byteList_prefix
#print axioms Field.cstring_grow_after_write
#print axioms Field.freshString_after_put
end ElfDenotation
