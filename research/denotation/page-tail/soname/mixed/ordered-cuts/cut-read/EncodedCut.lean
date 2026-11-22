import Patchelf.Elf.Encoder
import Patchelf.Elf.ByteLevel
import CutRead

open Patchelf.Elf Layout Encoder Writer

namespace CutRead

private theorem row_lane (rows : Array DynEntry) (r lane : Nat) (hr : r < rows.size)
    (hl : lane < Layout.dynEntrySize) :
    (writeArray DynEntry.write rows)[r*Layout.dynEntrySize+lane]? = rows[r].write[lane]? := by
  have row := writeArray_uniform_extract_at_index Layout.dynEntrySize DynEntry.write DynEntry.write_size rows r hr
  have bound : lane < ((writeArray DynEntry.write rows).extract (r*Layout.dynEntrySize)
      (r*Layout.dynEntrySize+Layout.dynEntrySize)).size := by rw [row, DynEntry.write_size]; exact hl
  have eq := ByteArray.getElem_extract bound
  have atLane := congrArg (fun b : ByteArray => b[lane]?) row
  dsimp only at atLane
  rw [getElem?_pos ((writeArray DynEntry.write rows).extract _ _) lane bound, eq] at atLane
  rw [getElem?_pos (writeArray DynEntry.write rows) _ (ByteArray.getElem_extract_aux bound)]
  exact atLane

/-- Only writes after the chosen section can supersede its content. -/
def laterClear (e : ElfFile) (d : Fin e.sections.size) : Prop :=
  ∀ j : Fin e.sections.size, d < j → e.sections[j.val].type = ShType.SHT_NOBITS ∨
    e.sections[j.val].type = ShType.SHT_NULL ∨ IntervalDisjoint e.sections[j.val].offset.val
      (e.sections[j.val].offset.val + e.sections[j.val].encodedSize) e.sections[d.val].offset.val
      (e.sections[d.val].offset.val + e.sections[d.val].encodedSize)

instance (e : ElfFile) (d : Fin e.sections.size) : Decidable (laterClear e d) := by
  unfold laterClear; infer_instance

theorem encoded_cut (e : ElfFile) (d : Fin e.sections.size) (keep : Array DynEntry) (row : DynEntry)
    (k r lane : Nat) (legal : k ≤ keep.size) (hr : r ≤ keep.size) (hl : lane < Layout.dynEntrySize)
    (content : e.sections[d.val].content = .dynamic (keep.insertIdxIfInBounds k row))
    (clear : laterClear e d) :
    (encodeBody e)[e.sections[d.val].offset.val+(r*Layout.dynEntrySize+lane)]? =
      (atCut (keep.map DynEntry.write) row.write k r).bind (·[lane]?) := by
  let rows := keep.insertIdxIfInBounds k row
  have size : rows.size = keep.size+1 := by simp [rows, Array.insertIdxIfInBounds, legal]
  have inside : r < rows.size := by omega
  let pos := r*Layout.dynEntrySize+lane
  let sec := e.sections[d.val]
  have nb : sec.type ≠ ShType.SHT_NOBITS := by simp [sec, Section.type, content, SectionContent.type]; decide
  have nl : sec.type ≠ ShType.SHT_NULL := by simp [sec, Section.type, content, SectionContent.type]; decide
  have wire : sec.writeContent = writeArray DynEntry.write rows := by simp [sec, Section.writeContent, content, rows]
  have width : sec.encodedSize = rows.size*Layout.dynEntrySize := by
    rw [← Section_writeContent_size_eq, wire, writeArray_size_of_uniform DynEntry.write Layout.dynEntrySize DynEntry.write_size]
  have within : pos < sec.encodedSize := by rw [width]; unfold pos; change lane < 16 at hl; change r*16+lane < rows.size*16; omega
  have fit := section_end_le_encodedFileSize e d d.isLt nb nl
  have eq : Reader.readU8 (encodeBody e) (sec.offset.val+pos) = Reader.readU8 sec.writeContent pos := by
    rw [encodeBody_eq]
    apply readU8_lastSection e.sections _ d d.isLt nb nl _ _ pos within
    · simpa only [splice_size, zeroBytes_size] using fit
    · exact fun j hj gt => clear ⟨j,hj⟩ gt
  have lhs : sec.offset.val+pos < (encodeBody e).size := by rw [encodeBody_size_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left within _) fit
  have rhs : pos < sec.writeContent.size := by simpa only [Section_writeContent_size_eq] using within
  rw [← byte_read keep row k r lane legal DynEntry.write, getElem?_pos rows r inside]
  change (encodeBody e)[sec.offset.val+pos]? = rows[r].write[lane]?
  rw [← row_lane rows r lane inside hl, ← wire]
  change (encodeBody e)[sec.offset.val+pos]? = sec.writeContent[pos]?
  simpa only [getElem?_pos (encodeBody e) (sec.offset.val+pos) lhs, getElem?_pos sec.writeContent pos rhs, Reader.readU8, dif_pos lhs,
    dif_pos rhs, Option.some.injEq] using eq

/-- The data expression returned by CaseRestore.fixed retains every earlier body byte. -/
theorem before_hole (src b suffix : ByteArray) (start len i : Nat) (before : i < start) (fit : i < b.size) :
    ((src.copySlice start b start len) ++ suffix)[i]? = b[i]? := by
  rw [ByteArray.copySlice_eq_append]
  have early : i < (b.extract 0 start).size := by simp [ByteArray.size_extract]; omega
  simp only [getElem?_def]
  split
  · simp only [Option.some.injEq]
    rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_left early, ByteArray.getElem_extract]
    simp
  · rename_i bad
    simp only [ByteArray.size_append] at bad
    omega

#print axioms before_hole
#print axioms encoded_cut
end CutRead
