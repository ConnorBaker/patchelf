import SingletonRole
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord

theorem scalar_frame (license : Licensed src ws frame) (mem : (⟨pos,4⟩ : Span) ∈ frame) :
    (Format.mk false false).read (emit src ws) pos 4 = (Format.mk false false).read src pos 4 := by
  have fits : pos+4 ≤ src.size := (license.2 _ mem).1
  have fitOut : pos+4 ≤ (emit src ws).size := by simpa only [emit_size] using fits
  have same := (ByteArray.extract_eq_extract_iff_getElem (as := emit src ws) (bs := src) (i := pos) (j := pos) (len := 4) fitOut fits).mp (emit_read license mem)
  have bytes (i : Nat) (h : i < 4) : (emit src ws)[pos+i]? = src[pos+i]? := by
    rw [getElem?_pos _ _ (by rw [emit_size]; omega),getElem?_pos _ _ (by omega),same i h]
  have b0 := bytes 0 (by decide)
  have b1 := bytes 1 (by decide)
  have b2 := bytes 2 (by decide)
  have b3 := bytes 3 (by decide)
  simp only [Nat.add_zero] at b0
  simp [Format.read,Format.digit,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    List.range'_succ,b0,b1,b2,b3]

theorem origin_size (v : View) (ls : List LoadPages) (bs : ByteArray) (ws : Words) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit bs ws) a n = v.runtimeOrigin (some ls) bs a n := by
  unfold View.runtimeOrigin
  cases h : pageOrigin ls ⟨a,n⟩ <;> simp [emit_size,bind,Except.bind]

/-- Consume a shared DYNAMIC/pool election as the source of the schema and
    derive the changed filename and retained auxiliary interpretation. -/
theorem oneGroup_after {v : View} {bs : ByteArray} {layers : List LoadPages} {origin va pos : Nat}
    {rows : Array (Nat × Nat)} {poolBytes name : ByteArray} {poolAt code : Nat}
    (fmt : v.format = ⟨false,false⟩)
    (selected : v.mappedStringTable bs layers origin = .ok (rows,poolAt,poolBytes))
    (sameTable : v.mappedStringTable (emit bs ws) layers origin = v.mappedStringTable bs layers origin)
    (tag : rows.filter (·.1 == 0x6ffffffe) = #[(0x6ffffffe,va)])
    (aligned : (va%4 == 0 && va+16 ≤ 2^32) = true)
    (hdr : v.runtimeOrigin (some layers) bs va 16 = .ok ⟨pos,16⟩)
    (reqRead : (requirement v.format ⟨pos,bs.size-pos⟩ (site pos ⟨poolBytes⟩)).run bs = .ok (req,reads))
    (support : ∀ s ∈ reads, (s.pos ≥ pos &&
      (v.runtimeOrigin (some layers) bs (va+(s.pos-pos)) s.len).toOption == some s) = true)
    (last : v.format.read bs (pos+12) 4 = 0)
    (licensed : Licensed bs ws (⟨pos+12,4⟩ :: reads))
    (chosen : (site pos ⟨poolBytes⟩).choose (name,name) = some code)
    (member : ((site pos ⟨poolBytes⟩).word,encode v.format 4 code) ∈ ws) :
    MappedRequirements.atRole v (emit bs ws) layers origin = .ok [⟨site pos ⟨poolBytes⟩,name,req⟩] := by
  rw [fmt] at reqRead member last
  have lic : Licensed bs ws reads := ⟨licensed.1,fun s h => licensed.2 s (List.mem_cons_of_mem _ h)⟩
  obtain ⟨nameRead,aux⟩ := word_and_requirements reqRead lic chosen member
  apply oneGroup (sameTable.trans selected) tag aligned ((origin_size ..).trans hdr)
  · simpa only [fmt] using nameRead
  · simpa only [fmt,emit_size] using aux
  · simpa only [origin_size] using support
  · rw [fmt,scalar_frame licensed List.mem_cons_self,last]

end VersionWord
