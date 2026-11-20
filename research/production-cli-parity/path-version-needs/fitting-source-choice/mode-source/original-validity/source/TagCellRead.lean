import TagMapRead
import RetagValid
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace OriginalComparison.ModeImage
open OriginalComparison.ModeValidity

def tagBytes (force : Bool) : ByteArray := encode ⟨true,false⟩ 8 (if force then 15 else 29)

def EntryResource (src : ByteArray) (ws : Words) (off : Nat) (force : Bool) : Prop :=
  Licensed src ws [⟨off+8,8⟩] ∧
  if (Decode.decodeDynEntry src off).tag = .rpath ∨ (Decode.decodeDynEntry src off).tag = .runpath
  then (⟨off,8⟩,tagBytes force) ∈ ws else Licensed src ws [⟨off,8⟩]

theorem word_read (src : ByteArray) (ws : Words) (off : Nat)
    (lic : Licensed src ws [⟨off,8⟩]) :
    Reader.readU64 (emit src ws) off = Reader.readU64 src off := by
  have bound := (lic.2 ⟨off,8⟩ (by simp)).1
  have bytes := emit_read lic (s:=⟨off,8⟩) (by simp)
  rw [← Nat.add_zero off, readU64_extract_eq _ off 8 0 (by omega) (by simpa only [emit_size] using bound),
    readU64_extract_eq src off 8 0 (by omega) bound]
  exact congrArg (fun b => Reader.readU64 b 0) bytes

theorem entry_retag (valid : Licensed src ws []) (res : EntryResource src ws off force) :
    Decode.decodeDynEntry (emit src ws) off = retag force (Decode.decodeDynEntry src off) := by
  obtain ⟨value,tag⟩ := res
  have val := word_read src ws (off+8) value
  by_cases path : (Decode.decodeDynEntry src off).tag = .rpath ∨ (Decode.decodeDynEntry src off).tag = .runpath
  · have member : (⟨off,8⟩,tagBytes force) ∈ ws := by simpa only [path,ite_true] using tag
    have bytes := emit_word valid member
    have fits : off+8 ≤ src.size := (valid.1 _ member).1
    have tagread : Reader.readU64 (emit src ws) off = if force then 15 else 29 := by
      rw [← Nat.add_zero off,readU64_extract_eq _ off 8 0 (by omega) (by simpa only [emit_size] using fits)]
      change Reader.readU64 ((Span.mk off 8).bytes (emit src ws)) 0 = _
      rw [bytes]
      cases force <;> decide
    cases force <;> simp_all [retag,Decode.decodeDynEntry] <;> decide
  · have lic : Licensed src ws [⟨off,8⟩] := by simpa only [path,ite_false] using tag
    have keep := word_read src ws off lic
    rw [retag,if_neg path]
    simp only [Decode.decodeDynEntry,Nat.add_zero]
    rw [keep,val]
end OriginalComparison.ModeImage
