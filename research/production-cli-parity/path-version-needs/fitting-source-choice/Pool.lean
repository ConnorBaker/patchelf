import SelectedProduced
open Patchelf Patchelf.Elf ClassView Patchelf.Research.VerdefPath

namespace DirectFitting
theorem countedPrefix (src path : ByteArray) (stop : Nat)
    (bound : stop < src.size) (fit : path.size ≤ stop) :
    (rewritePathRange src 0 stop path).extract 0 (path.size+1) = path.push 0 := by
  generalize B : rewritePathRange src 0 stop path = b
  have len : b.size = src.size := B ▸ rewrite_size src path 0 stop (by omega) bound (by omega)
  change b.extract 0 (path.size+1) = path.push 0
  have restore : (path.push 0).extract 0 (path.size+1) = path.push 0 := by
    simpa only [ByteArray.size_push] using (ByteArray.extract_zero_size : (path.push 0).extract 0 (path.push 0).size = path.push 0)
  rw [←restore]
  have ext := ByteArray.extract_eq_extract_iff_getElem (as:=b) (bs:=path.push 0) (i:=0) (j:=0) (len:=path.size+1) (by omega) (by simp)
  simp only [Nat.zero_add] at ext
  apply ext.2
  intro k hk
  apply Option.some.inj
  rw [←getElem?_pos b k (by omega),←getElem?_pos (path.push 0) k (by simpa using hk)]
  rw [←B]
  change (rewritePathRange src 0 stop path)[k]? = (path.data.push 0)[k]?
  rw [rewrite_byte _ _ _ _ _ (by omega) bound (by omega),Array.getElem?_push]
  by_cases live : k < path.size
  · simp [live, Nat.ne_of_lt live,Ne.symm (Nat.ne_of_lt live)]
    rfl
  · have eq : k = path.size := by omega
    simp [eq]

private theorem liftPrefix (out : ByteArray) (pool span : Span) (i n : Nat)
    (start : span.pos = pool.pos+i) (f : n ≤ span.len) (p : i+n ≤ pool.len) :
    (pool.bytes out).extract i (i+n) = (span.bytes out).extract 0 n := by
  simp only [Span.bytes,ByteArray.extract_extract,Nat.add_zero]
  rw [start]
  congr 1
  omega

theorem fromPool {src path : ByteArray} {slot : MappedPathSet.VersionSlot src}
    (pool : Span) (old : ByteArray) (i : Nat)
    (done : MappedPathSet.versionSlot src pool i old path = .ok slot)
    (fits : path.size ≤ slot.stop) (room : i+path.size+1 ≤ pool.len) :
    let out := StoredNeeded.emit src [(slot.span,slot.bytes)]
    (StringTable.mk (pool.bytes out)).lookup i = some ((StringTable.findNullFrom path 0 0).getD path) := by
  obtain ⟨_,_,source,roles⟩ := VersionNameUse.slot_inputs src pool i old path done
  have shape := (VersionNameUse.slot_fields src pool i old path source roles done).2.1
  obtain ⟨patch,bound,_⟩ := VersionNameUse.slot_patch src pool i old path done
  let out := StoredNeeded.emit src [(slot.span,slot.bytes)]
  have word : slot.span.bytes out = slot.bytes := DynamicRows.written slot.licensed (by simp)
  have front := countedPrefix (slot.span.bytes src) path slot.stop bound fits
  rw [←patch,←word] at front
  have len := (VersionNameUse.slot_fields src pool i old path source roles done).2.2.2.1
  have off : slot.span.pos = pool.pos+i := congrArg Span.pos shape
  have cap : path.size+1 ≤ slot.span.len := by rw [shape]; dsimp; omega
  apply StringTable.lookup_of_stored_bytes
  simpa only [Nat.add_assoc] using (liftPrefix out pool slot.span i (path.size+1) off cap (by omega)).trans front
#print axioms fromPool
end DirectFitting
