import MovedNames
import Entry
open Patchelf Elf ClassView MappedPathSet CLI
namespace DefinedPool

/-- Both branches of the actual typed string choice preserve every old lookup. -/
def chosenPool (ds : StringTable) (raw : ByteArray) :=
  match ds.findOffsetOf raw with | some _ => ds | none => (ds.appendPathBytes raw).toTable

theorem chosenLookup {pool : StringTable} (was : pool.lookup k=some n) (raw : ByteArray) :
    (chosenPool pool raw).lookup k=some n := by
  unfold chosenPool
  split
  · exact was
  · have h := stored was
    have fits := congrArg ByteArray.size h
    simp only [ByteArray.size_extract,ByteArray.size_push] at fits
    have written : (pool.appendPathBytes raw).bytes = pool.bytes ++ raw.push 0 := by
      change (pool.bytes ++ raw).push 0 = _
      rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc, ByteArray.append_toByteArray_singleton]
    have same : (pool.appendPathBytes raw).bytes.extract k (k+n.size+1) = n.push 0 := by
      rw [written,ByteArray.extract_append]
      simp [Nat.sub_eq_zero_of_le (by omega : k+n.size+1 ≤ pool.bytes.size),Nat.sub_eq_zero_of_le (by omega : k ≤ pool.bytes.size),h]
    exact (StringTable.lookup_of_stored_bytes _ _ _ same).trans
      ((StringTable.lookup_of_stored_bytes _ _ _ h).symm.trans was)

end DefinedPool
