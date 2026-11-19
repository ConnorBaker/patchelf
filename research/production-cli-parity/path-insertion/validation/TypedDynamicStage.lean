import DynamicRows
import NativeWord64
import TypedDynamic
namespace Patchelf.Research.TypedDynamic
open Elf ClassView ClassWrites ProductionInsertion SourceStage

theorem rawWord64 (v : View) (p : PathPlacement) (bytes : ByteArray) (i : Nat) (b : Bool)
    (format : v.format = ⟨true,false⟩) :
    rawWord v bytes p i b = (Reader.readU64 bytes (p.dynamic.pos+i*16+(if b then 8 else 0))).toNat := by
  cases b <;> simp only [rawWord,rowSpan,format] <;>
    exact TypedTables.read64 bytes _

theorem code_iff (a b : DynTag) : a = b ↔ a.encodeU64.toNat = b.encodeU64.toNat := by
  constructor
  · rintro rfl; rfl
  · intro equal
    have same := UInt64.toNat.inj equal
    have := congrArg DynTag.decodeU64 same
    simpa only [DynTag.decodeU64_encodeU64] using this

/-- Copying the enlarged pool preserves each actual word in the source DYNAMIC span. -/
theorem copy_word (payload mid : ByteArray) (p : PathPlacement) (i : Nat) (b : Bool)
    (fits : p.off+payload.size ≤ mid.size)
    (inside : i*16+16 ≤ p.dynamic.len)
    (apart : p.dynamic.pos+p.dynamic.len ≤ p.off ∨ p.off+payload.size ≤ p.dynamic.pos) :
    Reader.readU64 (copyPool payload mid p.off) (p.dynamic.pos+i*16+(if b then 8 else 0)) =
      Reader.readU64 mid (p.dynamic.pos+i*16+(if b then 8 else 0)) := by
  apply UInt64.toNat.inj
  rw [←TypedTables.read64,←TypedTables.read64]
  apply read_frame
  intro j hj
  apply copy_frame _ _ _ _ fits
  cases b <;> simp at * <;> omega


/-- Scalar observations are derived from the original nine writes, including
last-write priority; they are not supplied target decoder hypotheses. -/
theorem stage_words (v : View) (src mid : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat))
    (format : v.format = ⟨true,false⟩) (source : RowSource v src p old)
    (reads : ∀ q, (∀ a ∈ p.assignments v, compatible a q) →
      v.format.read mid q.pos q.len = readEdits src v.format (p.assignments v) q)
    (i : Nat) (hi : i < old.size+2) :
    (Reader.readU64 mid (p.dynamic.pos+i*16) =
      if p.stop=i then UInt64.ofNat p.tag else Reader.readU64 src (p.dynamic.pos+i*16)) ∧
    (Reader.readU64 mid (p.dynamic.pos+i*16+8) =
      if p.stop=i then UInt64.ofNat p.oldSize else if p.strsz=i then UInt64.ofNat p.poolSize
      else if p.strtab=i then UInt64.ofNat p.addr else Reader.readU64 src (p.dynamic.pos+i*16+8)) := by
  constructor
  · have n : rawWord v mid p i false = if p.stop=i then p.tag else rawWord v src p i false := by
      simpa [rawWord] using rows_value v src mid p reads i false (source.apart ⟨i,hi⟩ false)
    rw [rawWord64 _ _ _ _ _ format,rawWord64 _ _ _ _ _ format] at n
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at n
    simpa only [apply_ite,UInt64.ofNat_toNat] using congrArg UInt64.ofNat n
  · have n : rawWord v mid p i true = if p.stop=i then p.oldSize else if p.strsz=i then p.poolSize
        else if p.strtab=i then p.addr else rawWord v src p i true := by
      simpa [rawWord] using rows_value v src mid p reads i true (source.apart ⟨i,hi⟩ true)
    rw [rawWord64 _ _ _ _ _ format,rawWord64 _ _ _ _ _ format] at n
    simp only [ite_true] at n
    by_cases a : p.stop=i
    · simpa only [if_pos a,UInt64.ofNat_toNat] using congrArg UInt64.ofNat n
    · by_cases b : p.strsz=i
      · simpa only [if_neg a,if_pos b,UInt64.ofNat_toNat] using congrArg UInt64.ofNat n
      · by_cases c : p.strtab=i
        · simpa only [if_neg a,if_neg b,if_pos c,UInt64.ofNat_toNat] using congrArg UInt64.ofNat n
        · simpa only [if_neg a,if_neg b,if_neg c,UInt64.ofNat_toNat] using congrArg UInt64.ofNat n


theorem source_codes (v : View) (src : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat))
    (pre : Array DynEntry) (format : v.format = ⟨true,false⟩)
    (source : RowSource v src p old) (length : pre.size = old.size)
    (ground : ∀ i (hi : i < pre.size), Decode.decodeDynEntry src (p.dynamic.pos+i*16) = pre[i])
    (i : Nat) (hi : i < pre.size) :
    (pre[i]).tag.encodeU64.toNat = (old[i]'(by omega)).1 := by
  have typed := congrArg (fun e : DynEntry => e.tag.encodeU64.toNat) (ground i hi)
  simp only [Decode.decodeDynEntry,Nat.add_zero,DynTag.encodeU64_decodeU64] at typed
  have raw := (source.active ⟨i,by omega⟩).2.1
  rw [rawWord64 _ _ _ _ _ format] at raw
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at raw
  exact typed.symm.trans raw

theorem stage_rows (v : View) (src mid : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat))
    (pre : Array DynEntry) (pathTag : DynTag) (format : v.format = ⟨true,false⟩)
    (source : RowSource v src p old) (length : pre.size = old.size)
    (ground : ∀ i (hi : i < pre.size), Decode.decodeDynEntry src (p.dynamic.pos+i*16) = pre[i])
    (pathCode : p.tag = pathTag.encodeU64.toNat)
    (reads : ∀ q, (∀ a ∈ p.assignments v, compatible a q) →
      v.format.read mid q.pos q.len = readEdits src v.format (p.assignments v) q) :
    ∀ i (hi : i < pre.size+2), Decode.decodeDynEntry mid (p.dynamic.pos+i*16) =
      (insert pre (UInt64.ofNat p.addr) (UInt64.ofNat p.poolSize) pathTag (UInt64.ofNat p.oldSize)
        (Decode.decodeDynEntry src (p.dynamic.pos+(old.size+1)*16)))[i]'(by simp;omega) := by
  intro i hi
  obtain ⟨tag,value⟩ := stage_words v src mid p old format source reads i (by omega)
  by_cases previous : i < pre.size
  · have notStop : p.stop ≠ i := by have := source.stop;omega
    rw [if_neg notStop] at tag value
    rw [row_revalue src mid _ _ tag value,ground i previous]
    have oldValue : Reader.readU64 src (p.dynamic.pos+i*16+8) = (pre[i]).value := by
      simpa only [Decode.decodeDynEntry] using congrArg DynEntry.value (ground i previous)
    have code := source_codes v src p old pre format source length ground i previous
    have tab : (pre[i]).tag = .strtab ↔ p.strtab=i := by
      rw [code_iff,code]
      exact (source.active ⟨i,by omega⟩).2.2.2.1
    have len : (pre[i]).tag = .strsz ↔ p.strsz=i := by
      rw [code_iff,code]
      exact (source.active ⟨i,by omega⟩).2.2.2.2
    have expected : (insert pre (UInt64.ofNat p.addr) (UInt64.ofNat p.poolSize) pathTag (UInt64.ofNat p.oldSize)
        (Decode.decodeDynEntry src (p.dynamic.pos+(old.size+1)*16)))[i]'(by simp;omega) =
        rewrite (UInt64.ofNat p.addr) (UInt64.ofNat p.poolSize) pre[i] := by
      have beforeLast : i < pre.size+1 := by omega
      simp [insert,Array.getElem_push,previous,beforeLast]
    rw [expected]
    by_cases a : (pre[i]).tag = .strtab
    · have atTab := tab.mp a
      have notLen : p.strsz ≠ i := by rw [←atTab];exact Ne.symm source.distinct
      simp [rewrite,a,atTab,notLen]
    · by_cases b : (pre[i]).tag = .strsz
      · simp [rewrite,b,len.mp b]
      · simp [rewrite,a,b,mt tab.mpr a,mt len.mpr b,oldValue]
  · by_cases next : i = pre.size
    · have atStop : p.stop=i := by rw [source.stop];omega
      rw [if_pos atStop] at tag value
      have eq : Decode.decodeDynEntry mid (p.dynamic.pos+i*16) = ⟨pathTag,UInt64.ofNat p.oldSize⟩ := by
        apply row_words
        · simpa only [pathCode,UInt64.ofNat_toNat] using tag
        · exact value
      rw [eq]
      simp [insert,Array.getElem_push,next]
    · have last : i = old.size+1 := by omega
      have notStop : p.stop ≠ i := by rw [source.stop];omega
      have noLen : p.strsz ≠ i := by have := source.strsz;omega
      have noTab : p.strtab ≠ i := by have := source.strtab;omega
      rw [if_neg notStop] at tag value
      rw [if_neg noLen,if_neg noTab] at value
      have eq : Decode.decodeDynEntry mid (p.dynamic.pos+i*16) = Decode.decodeDynEntry src (p.dynamic.pos+i*16) := by
        simp only [Decode.decodeDynEntry,Nat.add_zero,tag,value]
      rw [eq]
      simp only [last]
      simp [insert,Array.getElem_push,length]

/-- The real original stage followed by its interior pool copy decodes to the
predicted typed rows. All premises concern the original source and planned writes. -/
theorem original_decode (v : View) (src : ByteArray) (p : PathPlacement)
    (pool : ClassView.Section) (payload : ByteArray) (old : Array (Nat × Nat))
    (pre : Array DynEntry) (pathTag : DynTag) (format : v.format = ⟨true,false⟩)
    (source : RowSource v src p old) (free : FreeOwners v src p.ds)
    (fit : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value)
    (length : pre.size = old.size)
    (ground : ∀ i (hi : i < pre.size), Decode.decodeDynEntry src (p.dynamic.pos+i*16) = pre[i])
    (pathCode : p.tag = pathTag.encodeU64.toNat) (pathNonNull : pathTag ≠ .null)
    (poolFit : p.off+payload.size ≤ src.size)
    (apart : p.dynamic.pos+p.dynamic.len ≤ p.off ∨ p.off+payload.size ≤ p.dynamic.pos) :
    ∃ mid, originalStage v src p pool payload = .ok mid ∧ mid.size = src.size ∧
      Decode.decodeDynamic (copyPool payload mid p.off) p.dynamic.pos (p.dynamic.len/16) =
        insert pre (UInt64.ofNat p.addr) (UInt64.ofNat p.poolSize) pathTag (UInt64.ofNat p.oldSize)
          (Decode.decodeDynEntry src (p.dynamic.pos+(old.size+1)*16)) := by
  obtain ⟨mid,built,sameSize,reads,_⟩ := original_effect v src p pool payload free fit
  refine ⟨mid,built,sameSize,?_⟩
  have nonNull : ∀ e ∈ pre, e.tag ≠ .null := by
    intro e member equal
    obtain ⟨i,hi,entryEq⟩ := Array.getElem_of_mem member
    have code := source_codes v src p old pre format source length ground i hi
    have nonzero := (source.active ⟨i,by omega⟩).1
    have zero : (pre[i]).tag.encodeU64.toNat = 0 := by rw [entryEq,equal];rfl
    exact nonzero (code.symm.trans zero)
  have stopped : (Decode.decodeDynEntry src (p.dynamic.pos+(old.size+1)*16)).tag = .null := by
    have raw := source.terminator
    rw [rawWord64 _ _ _ _ _ format] at raw
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at raw
    have word : Reader.readU64 src (p.dynamic.pos+(old.size+1)*16) = 0 := UInt64.toNat.inj raw
    simp only [Decode.decodeDynEntry,Nat.add_zero,word]
    rfl
  have room : pre.size+2 ≤ p.dynamic.len/16 := by
    have := source.room
    simp [format,Format.dynamic,Schema.size,Format.word] at this
    omega
  apply decode_insert _ _ _ nonNull pathNonNull stopped room
  intro i hi
  have bound : i < pre.size+2 := by simpa only [insert_size] using hi
  have rows := stage_rows v src mid p old pre pathTag format source length ground pathCode reads i bound
  have inside : i*16+16 ≤ p.dynamic.len := by omega
  have tag := copy_word payload mid p i false (by omega) inside apart
  have value := copy_word payload mid p i true (by omega) inside apart
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at tag
  simp only [ite_true] at value
  have copied : Decode.decodeDynEntry (copyPool payload mid p.off) (p.dynamic.pos+i*16) =
      Decode.decodeDynEntry mid (p.dynamic.pos+i*16) := by
    simp only [Decode.decodeDynEntry,Nat.add_zero,tag,value]
  exact copied.trans rows
end Patchelf.Research.TypedDynamic
