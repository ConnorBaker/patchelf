import ReopenedPlan
import FiniteValidation
open Patchelf.Elf Patchelf.Elf.Encoder
namespace FirstStage

def structuredParse (page : Option Nat) (src : ByteArray) (e edit : ElfFile) (ready : Direct src e edit) :
    let out := encodeEditWith page e edit (some src)
    Except String ((p : ParsedElf) × PLift (parse out = .ok p ∧ validateBytes out = .ok ())) := do
  let b := placed src e edit
  let t := syncDtStrszInFile b
  let stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent b ready.width)
  let pre ← encoding? t stable ready.separate
  let ⟨l⟩ ← requireFact "ELF structural/resource conditions" (t.IsLoadable ∧ t.shdrSectionDisjoint ∧ t.sectionFileInSomePtLoad)
  let p : ParsedElf := ⟨t,l.1.toIsValid⟩
  return ⟨p,⟨by
    have evaluated := normalEncoding page src e edit ready
    have decoded := evaluated ▸ parse_encode_roundtrip p pre.down
    exact ⟨decoded,by rw [validateBytes,decoded]; exact (Patchelf.Research.ProductionInsertion.validate_iff t).mpr l⟩⟩⟩

end FirstStage
#print axioms FirstStage.structuredParse
