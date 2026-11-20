import NativeValidation
import Patchelf.Elf.RuntimePathStop
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.NativeExtents

def validationModel (src : ByteArray) (r : Read) :=
  qualifyFile src (r.words src) r.head.dyn.file.pos ((r.rows.filter DynamicRows.retained).map
    fun row => ⟨DynTag.decodeU64 row.1.toUInt64,row.2.toUInt64⟩)

theorem emitted_valid (r : Read) (admitted : (validationModel src r).isOk = true) :
    validateBytes (emit src (r.words src)) = .ok () := by
  cases e : validationModel src r with
  | error _ => simp [e,Except.isOk,Except.toBool] at admitted
  | ok v => exact v.down


private theorem parse_image {bs : ByteArray} (read : parse bs = .ok pe) :
    parseImage bs = .ok pe.elf := by
  unfold parse at read
  cases snap : parseImage bs with
  | error _ => simp [snap,bind,Except.bind] at read
  | ok e =>
    simp only [snap,bind,Except.bind] at read
    split at read
    · cases read; rfl
    · repeat' split at read
      all_goals cases read

private theorem parsed_records_source (read : parse bs = .ok pe) :
    Parse.parseHeader bs = .ok pe.elf.header ∧
    pe.elf.phdrs = Decode.decodePhdrs bs pe.elf.header.phoff.val pe.elf.header.phnum.toNat := by
  have image := parse_image read
  unfold parseImage at image
  cases header : Parse.parseHeader bs with
  | error e => simp [header,bind,Except.bind] at image
  | ok h =>
    simp only [header,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at image
    rw [←image]
    exact ⟨rfl,rfl⟩

def recordFrame (h : ElfHeader) : List Span := ⟨0,64⟩ :: phSpan h :: headerSpans h

theorem parsed_records (r : Read) (input : parse src = .ok old)
    (frame : Licensed src (r.words src) (recordFrame old.elf.header))
    (admitted : (validationModel src r).isOk = true) :
    ∃ new, parse (emit src (r.words src)) = .ok new ∧
      new.elf.header = old.elf.header ∧ new.elf.phdrs = old.elf.phdrs ∧
      originalRows (emit src (r.words src)) old.elf.header = originalRows src old.elf.header := by
  have valid := emitted_valid r admitted
  unfold validateBytes at valid
  cases parsed : parse (emit src (r.words src)) with
  | error _ => simp [parsed] at valid
  | ok new =>
    obtain ⟨newH,newP⟩ := parsed_records_source parsed
    obtain ⟨oldH,oldP⟩ := parsed_records_source input
    have hdr := Parse.header_frame (emit_size (ws:=r.words src) (src:=src))
      (emit_read frame (s:=⟨0,64⟩) (by simp [recordFrame]))
    have eq := Except.ok.inj (newH.symm.trans (hdr.trans oldH))
    refine ⟨new,rfl,eq,?_,?_⟩
    · rw [newP,oldP,eq]; apply samePhdrs _ frame (by simp [recordFrame])
    · apply sameShdrs _ ⟨frame.1,fun s mem => frame.2 s (by simp [recordFrame,mem])⟩

#print axioms parsed_records
end Patchelf.Elf.ClassView.RuntimePathStop
