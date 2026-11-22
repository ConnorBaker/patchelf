import RestoreForecast
import StoredReads
open Patchelf Elf Encoder ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI FileTrailer
namespace DynamicStorage

/-- Interpret the actually selected owner with its declared section lengths.
    The precomputed typed validity remains sufficient for this interpretation. -/
def owner (m : Moved.Image src) (t : ElfFile) (v : t.IsValid) : E {o // ∃ pe,
    parse m.clean=.ok pe ∧ ownership m.clean pe.elf=o} := do
  let n := m.file.size
  let hdr := m.file.window ⟨0,64⟩
  let virtual := hdr ++ zeroBytes (n-hdr.size)
  let ⟨width⟩ ← demand (hdr.size=64 ∧ 64≤n) "ELF header extent"
  have len : virtual.size=n := by simp only [virtual,ByteArray.size_append,zeroBytes_size];omega
  have keep : m.file.window ⟨0,64⟩=virtual.extract 0 64 := (ByteArray.extract_append_eq_left width.1.symm).symm
  let ⟨h,head⟩ ← getRead ((Parse.parseHeader virtual).mapError reprStr)
  have hd : Parse.parseHeader virtual=.ok h := by
    cases z : Parse.parseHeader virtual <;> simp_all [Except.mapError]
  let ⟨fit⟩ ← demand (CleanTyped.Fits m.file.size h) "original plan table extent"
  let e := CleanTyped.image m.file h
  let sh := CleanTyped.rows m.file h
  let ⟨ok⟩ ← structural m h t v
  have size : m.clean.size=m.file.size := by rw [m.fileActual];rfl
  let ⟨image,wire⟩ := ImageTyped.interpreted m h hd fit (size.trans len.symm) keep
  return ⟨TypedPlaced.owned e sh,⟨e,ok⟩,by
    simp only [parse,image,bind,Except.bind,show (CleanTyped.image m.file h).IsValid from ok,dif_pos,pure,Except.pure];rfl,by
    change TypedPlaced.owned e (Decode.decodeShdrs m.clean h.shoff.val h.shnum.toNat)=_
    rw [wire]⟩
end DynamicStorage
#print axioms DynamicStorage.owner
