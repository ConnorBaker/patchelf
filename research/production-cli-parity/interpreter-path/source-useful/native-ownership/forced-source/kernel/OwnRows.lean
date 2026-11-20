import TableProjection
import Observed
namespace Patchelf.Research.TinyInterpreter
open Elf Elf.ClassView Elf.Encoder Elf.Writer
private abbrev wideLE : Format := ⟨true,false⟩
private def header (e : ElfFile) := e.header.write
private def programs (e : ElfFile) := writeArray ProgramHeader.write e.phdrs
private def sections (e : ElfFile) := writeArray SectionHeader.write (e.sections.map toShdr)
def projected (e : ElfFile) (length : Nat) :=
  viewRows (header e) (programs e) (sections e) length e.header.phoff.val e.header.shoff.val

set_option maxRecDepth 8192 in
theorem projectOutput : view output = projected proposed 712 := by
  refine viewEncodedRows _ _ _ _ 712 64 4 56 520 3 64 wideLE total
    (extract_encode_eq_header_write _ ready.syncOk ready.layoutOk ready.spliceDisjoint) ?_ (by decide) (by decide)
    (extract_encode_eq_phdrs_writer _ ready.syncOk ready.layoutOk ready.spliceDisjoint)
    (extract_encode_eq_shdrs_writer _ ready.syncOk ready.layoutOk ready.spliceDisjoint)
    ?_ ?_ ?_ ?_ ?_ ?_ (by decide) (by decide)
  all_goals with_unfolding_all rfl

def elected (v : View) := (v.segments.find? (·.kind == 3)).map Segment.file

set_option maxRecDepth 8192 in
theorem selected : (projected proposed 712).map elected = .ok (some ⟨512,5⟩) := by with_unfolding_all rfl

theorem outputExtent : (view output).map elected = .ok (some ⟨512,5⟩) := by rw [projectOutput,selected]
#print axioms outputExtent
end Patchelf.Research.TinyInterpreter
