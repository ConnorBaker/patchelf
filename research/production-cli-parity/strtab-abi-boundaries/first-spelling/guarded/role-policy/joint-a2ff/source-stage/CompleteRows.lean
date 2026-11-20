import NoRuntime
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FirstStage

theorem rowCapture (out : ByteArray) (span : Span) (xs : List DynEntry) (mode : Bool) (z n : UInt64)
    (noZero : ∀ d ∈ xs, d.tag.encodeU64.toNat ≠ 0)
    (inside : span.within out.size) (whole : span.len % little.dynamic.size = 0)
    (room : xs.length+1 < span.len/little.dynamic.size)
    (bytes : span.bytes out = writeArray DynEntry.write (syncDtStrsz (listed xs mode z) n)) :
    little.rows out span = .ok ((wirePrefix xs mode n).map pair) := by
  let a := wirePrefix xs mode n
  let data := writeArray DynEntry.write (a.push ⟨.null,z⟩)
  have payload : span.bytes out = data := bytes.trans (by rw [sync_listed])
  obtain ⟨words,stop⟩ := full_pairs a z
  have live (i : Nat) (hi : i < a.size) : (rowWords little data i).1 ≠ 0 := by
    rw [show data = writeArray DynEntry.write (a.push ⟨.null,z⟩) from rfl,array_pair _ i (by simpa using Nat.lt_succ_of_lt hi)]
    change ((a.push ⟨.null,z⟩)[i]'_).tag.encodeU64.toNat ≠ 0
    rw [Array.getElem_push_lt hi]
    exact walking xs mode n noZero _ (Array.getElem_mem hi)
  have fit : a.size < span.len/little.dynamic.size := by simpa [a,wirePrefix] using room
  exact (activeRows little out data span a.size inside payload whole fit live stop).trans (congrArg Except.ok words)

end FirstStage
#print axioms FirstStage.rowCapture
