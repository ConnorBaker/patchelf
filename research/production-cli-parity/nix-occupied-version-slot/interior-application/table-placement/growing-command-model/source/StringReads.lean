import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Research.VerdefPath
open Elf ClassView

private theorem scan_end (b : ByteArray) (lo i : Nat) (text : ByteArray)
    (ordered : lo ≤ i) (read : StringTable.findNullFrom b lo i = some text) :
    ∃ stop, i ≤ stop ∧ stop < b.size ∧ b[stop]? = some 0 ∧ text = b.extract lo stop ∧
      ∀ j, i ≤ j → j < stop → b[j]? ≠ some 0 := by
  rw [StringTable.findNullFrom.eq_def] at read
  split at read
  next inside =>
    split at read
    next zero =>
      exact ⟨i,by omega,inside,by simpa [inside] using zero, (Option.some.inj read).symm,by omega⟩
    next nonzero =>
      obtain ⟨stop,le,bound,nul,bytes,rest⟩ := scan_end b lo (i+1) text (by omega) read
      refine ⟨stop,by omega,bound,nul,bytes,?_⟩
      intro j first last
      by_cases eq : j = i
      · subst j; simpa [inside] using nonzero
      · exact rest j (by omega) last
  next => contradiction
termination_by b.size-i

/-- A successful first-NUL lookup determines the complete byte support of the read,
    including its own terminator, even for a string-pool suffix or a named empty string. -/
theorem lookup_support {b text : ByteArray} {off : Nat} (read : (StringTable.mk b).lookup off = some text) :
    off+text.size < b.size ∧ b[off+text.size]? = some 0 ∧ text = b.extract off (off+text.size) ∧
      ∀ j, off ≤ j → j < off+text.size → b[j]? ≠ some 0 := by
  unfold StringTable.lookup at read
  split at read <;> try contradiction
  obtain ⟨stop,lo,hi,nul,bytes,nz⟩ := scan_end b off off text (by omega) read
  have sz := congrArg ByteArray.size bytes
  simp only [ByteArray.size_extract] at sz
  have stopAt : off+text.size = stop := by omega
  simpa only [stopAt] using And.intro hi (And.intro nul (And.intro bytes nz))

private theorem slice_eq {a b : ByteArray} {lo hi : Nat} (asize : hi ≤ a.size) (bsize : hi ≤ b.size)
    (same : ∀ j, lo ≤ j → j < hi → a[j]? = b[j]?) : a.extract lo hi = b.extract lo hi := by
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]; omega
  · intro i ha hb
    have idx : lo+i < hi := by simp only [ByteArray.size_extract] at ha; omega
    have left : lo+i < a.size := by omega
    have right : lo+i < b.size := by omega
    have eq := same (lo+i) (by omega) idx
    simpa [ByteArray.getElem_extract,left,right] using eq

theorem lookup_replay {a b text : ByteArray} {off : Nat} (read : (StringTable.mk a).lookup off = some text)
    (fit : off+text.size < b.size)
    (same : ∀ j, off ≤ j → j ≤ off+text.size → b[j]? = a[j]?) :
    (StringTable.mk b).lookup off = some text := by
  obtain ⟨hi,nul,bytes,nz⟩ := lookup_support read
  have n := same (off+text.size) (by omega) (by omega)
  rw [nul] at n
  have live (j : Nat) (first : off ≤ j) (last : j < off+text.size) :
      ∃ h : j < b.size, b[j]'h ≠ 0 := by
    have room : j < b.size := by omega
    have nozero : b[j]? ≠ some 0 := by rw [same j first (by omega)]; exact nz j first last
    exact ⟨room,by simpa [room] using nozero⟩
  have raw := StringTable.findNullFrom_of_runway b off (off+text.size)
    ⟨fit,by simpa [fit] using n⟩ live off (by omega) (by omega)
  have eq := slice_eq (a := b) (b := a) (lo := off) (hi := off+text.size)
    (by omega) (by omega) (fun j f l => same j f (by omega))
  simpa [StringTable.lookup,show ¬off ≥ b.size by omega,eq,←bytes] using raw

/-- Lift equality at physical file coordinates to the same byte in an
    in-bounds selected section. -/
theorem pool_byte {src : ByteArray} (pool : Span) (file : pool.pos+pool.len ≤ src.size)
    (i : Nat) (inside : i < pool.len) : (pool.bytes src)[i]? = src[pool.pos+i]? := by
  have fit : pool.pos+i < src.size := by omega
  have psize : (pool.bytes src).size = pool.len := by
    simp only [Span.bytes,ByteArray.size_extract]; omega
  have bound : i < (pool.bytes src).size := psize ▸ inside
  rw [getElem?_pos (pool.bytes src) i bound,getElem?_pos src (pool.pos+i) fit]
  simp [Span.bytes,ByteArray.getElem_extract]

/-- A source version-name span clear of the selected rewrite retains that lookup. -/
theorem pool_lookup_frame {src out text : ByteArray} (pool : Span) (start stop off : Nat)
    (file : pool.pos+pool.len ≤ src.size) (length : out.size = src.size)
    (frame : ∀ j, j < pool.pos+start ∨ pool.pos+stop < j → out[j]? = src[j]?)
    (found : (StringTable.mk (pool.bytes src)).lookup off = some text)
    (clear : off+text.size < start ∨ stop < off) :
    (StringTable.mk (pool.bytes out)).lookup off = some text := by
  have size (b : ByteArray) (h : pool.pos+pool.len ≤ b.size) : (pool.bytes b).size = pool.len := by
    simp only [Span.bytes,ByteArray.size_extract]; omega
  have outFits := length ▸ file
  have bounds := (lookup_support found).1
  rw [size src file] at bounds
  apply lookup_replay found (by rw [size out outFits]; exact bounds)
  intro j lo hi
  rw [pool_byte pool outFits j (by omega),pool_byte pool file j (by omega)]
  apply frame; omega

end Patchelf.Research.VerdefPath
