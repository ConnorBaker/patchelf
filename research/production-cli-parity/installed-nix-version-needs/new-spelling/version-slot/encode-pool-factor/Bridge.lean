import Factor
import RewriteSpan
import Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.PoolFactor
open Elf Elf.Encoder Elf.ClassView Elf.StoredNeeded

/-- The production encoder reduces to one NUL-inclusive assignment. All
    byte conditions are on the original file and its parsed template. -/
theorem encode_pool_word (src request : ByteArray) (e : ElfFile) (i ix n : Nat)
    (st : StringTable) (hi : i<e.sections.size)
    (content : (e.sections[i]'hi).content = .strtab st)
    (baseline : encodeBody e=src)
    (sourcePool : st.bytes=(Span.mk (e.sections[i]'hi).offset.val st.bytes.size).bytes src)
    (backed : (e.sections[i]'hi).offset.val+st.bytes.size ≤ src.size)
    (inside : ix+n<st.bytes.size)
    (separate : ∀ s ∈ e.sections.toList.drop (i+1),
      Separated (encodedFileSize e) ((e.sections[i]'hi).offset.val+ix) (n+1) s) :
    let slot := Span.mk ((e.sections[i]'hi).offset.val+ix) (n+1)
    let patch := rewritePathRange (slot.bytes src) 0 n request
    encodeBody (e.updateSectionContent i
      (.strtab ⟨rewritePathRange st.bytes ix (ix+n) request⟩)) = emit src [(slot,patch)] := by
  let pool := Span.mk (e.sections[i]'hi).offset.val st.bytes.size
  let slot := Span.mk (pool.pos+ix) (n+1)
  let patch := rewritePathRange (slot.bytes src) 0 n request
  have original : (slot.bytes src).size=n+1 := by
    simp only [Span.bytes,ByteArray.size_extract,slot,pool]; omega
  have size : patch.size=n+1 := (PathRange.rewrite_size _ request n (by omega)).trans original
  have payload : rewritePathRange st.bytes ix (ix+n) request=splice st.bytes ix patch := by
    have h := (PathRange.pool_frame src request pool ix n backed inside).1
    change rewritePathRange st.bytes ix (ix+n) request = _
    rw [← sourcePool] at h
    rw [h]
    simp only [splice,size,if_pos (show ix+(n+1)≤st.bytes.size by omega)]
    simp only [patch,slot,Nat.add_assoc]
  have total : (encodeBody e).size=encodedFileSize e := by
    rw [encodeBody_eq]
    simp only [← Array.foldl_toList,fold_size,splice_size,zeroBytes_size]
  have fit : (e.sections[i]'hi).offset.val+st.bytes.size ≤ encodedFileSize e := by
    rw [baseline] at total
    omega
  rw [payload,encode_strtab e i ix st patch hi content fit (by omega)]
  · rw [baseline]
    change splice src (pool.pos+ix) patch=oneCopy src (pool.pos+ix) patch
    simp only [oneCopy,ByteArray.copySlice_eq_append,Nat.min_eq_left (show patch.size≤src.size-(pool.pos+ix) by dsimp [pool];omega)]
    simp [splice,show pool.pos+ix+patch.size≤src.size by dsimp [pool];omega]
  · simpa only [size] using separate
end Patchelf.Research.PoolFactor
