import TypedData
import Patchelf.Elf.ByteRoundtrip
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
def proposed : ElfFile :=
  let interp := {original.phdrs[0] with
    offset := ⟨512⟩, vaddr := ⟨512⟩, paddr := ⟨512⟩,
    filesz := ⟨5⟩, memsz := ⟨5⟩}
  let added := {interp with type := ⟨1⟩, align := ⟨16⟩}
  let content := SectionContent.raw ⟨1⟩ (by decide) ("./jj".toUTF8.push 0)
  let section' := {original.sections[1] with addr := ⟨512⟩, offset := ⟨512⟩, content}
  {original with
    header := {original.header with phnum := 4, shoff := ⟨520⟩},
    phdrs := #[interp,original.phdrs[1],original.phdrs[2],added],
    sections := #[original.sections[0],section',original.sections[2]]}

def moved : ParsedElf := ⟨proposed, by decide +kernel⟩
def newPath : ByteArray := "./jj".toUTF8
def choose : Except AdapterError ElfFile := do
  let v ← Adapter.ofElfFile original
  let z := Adapter.applyInterp original (setInterpreterBytes v newPath).interp
  let rows := updatePhdrsAfterMove z.phdrs none 0 0 z.interpIdx none z.sections
  return prepLayoutForEncodeWith (some 16) (syncDtStrszInFile {z with phdrs:=rows}) (some #[false,true,false])
set_option maxRecDepth 8192 in
theorem selected_layout : choose = .ok proposed := by with_unfolding_all rfl
#print axioms selected_layout
end Patchelf.Research.TinyInterpreter
