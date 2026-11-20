import Patchelf.Elf.MappedPathSet
import StringReads

open Patchelf.Elf Patchelf.Elf.ClassView
open Patchelf.Research.VerdefPath
namespace VersionNameUse
open StoredNeeded MappedPathSet

/-- The occurrence selected by the actual auxiliary decoder resolves in its own pool. -/
theorem auxiliary_lookup {f : Format} {s : Site} {raw : ByteArray} {last : Bool} {index next : Nat} {name : ByteArray}
    (hit : auxiliaryWith auxiliaryName f s raw last = .ok ((index,name),next)) :
    s.runtime.lookup index = some name := by
  unfold auxiliaryWith at hit
  cases hr : s.runtime.lookup (f.read raw 8 4) with
  | none => simp [Site.names,hr] at hit
  | some value =>
    cases hl : s.linked.lookup (f.read raw 8 4) with
    | none => simp [Site.names,hr,hl] at hit
    | some other =>
      simp [Site.names,hr,hl] at hit
      cases h : need (if last then f.read raw 12 4 == 0 else
        decide (f.read raw 12 4 ≥ 16) && f.read raw 12 4 % 4 == 0)
          "auxiliary count or link differs" with
      | error e => simp [h,Functor.map,Except.map] at hit
      | ok x =>
        simp [h,auxiliaryName,Functor.map,Except.map] at hit
        obtain ⟨⟨rfl,rfl⟩,_⟩ := hit
        exact hr

/-- Source designation and write authority suffice for the actual output lookup.
    The write may overlap the occurrence if it writes the same bytes. -/
theorem retained {src name : ByteArray} {pool : Span} {index : Nat}
    (bounds : pool.pos+pool.len ≤ src.size)
    (seen : (StringTable.mk (pool.bytes src)).lookup index = some name)
    (permitted : Licensed src ws reads) (member : versionNameSpan pool index name ∈ reads) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup index = some name := by
  let s := versionNameSpan pool index name
  have eq := emit_read permitted member
  have sf := (permitted.2 _ member).1
  have size (b : ByteArray) (h : pool.pos+pool.len ≤ b.size) : (pool.bytes b).size = pool.len := by
    simp only [Span.bytes,ByteArray.size_extract]; omega
  have last := (lookup_support seen).1
  rw [size src bounds] at last
  have bounded : pool.pos+pool.len ≤ (emit src ws).size := by simpa using bounds
  apply lookup_replay seen
  · simpa only [size _ bounded] using last
  · intro j lo hi
    rw [pool_byte pool bounded j (by omega),pool_byte pool bounds j (by omega)]
    have spanEq : s.bytes (emit src ws) = s.bytes src := eq
    let k := j-index
    have lk : k < s.len := by simp only [k,s,versionNameSpan]; omega
    have fit : s.pos+s.len ≤ src.size := sf
    have z : s.pos+k = pool.pos+j := by dsimp [s,k,versionNameSpan]; omega
    have srcByte := pool_byte s fit k lk
    have outByte := pool_byte s (src := emit src ws) (by simpa using fit) k lk
    rw [←z,←outByte,spanEq,srcByte]

end VersionNameUse
#print axioms VersionNameUse.retained
#print axioms VersionNameUse.auxiliary_lookup
