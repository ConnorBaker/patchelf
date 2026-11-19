import SectionBounds
namespace Patchelf.Research.SourceStage.Qualification
open Elf ClassView ProductionInsertion

private def slots : List Slot := [.ident,.kind,.machine,.version,.entry,.phoff,.shoff,.flags,.ehsize,
  .phentsize,.phnum,.shentsize,.shnum,.shstrndx,.offset,.address,.physicalAddress,.fileSize,
  .memorySize,.alignment,.name,.link,.info,.entrySize,.tag,.value]
private theorem covered (s : Slot) : s ∈ slots := by cases s <;> decide
local instance (P : Slot → Prop) [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ s ∈ slots, P s) ⟨fun h s => h s (covered s),fun h s _ => h s⟩
local instance formatEq (a b : Format) : Decidable (a = b) := by
  cases a; cases b; rw [Format.mk.injEq]; infer_instance
local instance spanEq (a b : Span) : Decidable (a = b) := by
  cases a; cases b; rw [Span.mk.injEq]; infer_instance
local instance {a q} : Decidable (compatible a q) := by unfold compatible Apart; infer_instance
local instance {a q} : Decidable (scalarKey a q) := by unfold scalarKey; infer_instance
local instance {as q x} : Decidable (sourceClaim as q x) := by cases x <;> unfold sourceClaim <;> infer_instance

private def requireProof (label : String) {P : Prop} [Decidable P] : Except String (PLift P) :=
  if h : P then return ⟨h⟩ else throw label

private def header (src : ByteArray) : Except String (PLift (HeaderFits src.size (sourceHeader src))) := do
  return ⟨⟨(←requireProof "header size").down,(←requireProof "type").down,(←requireProof "version").down,
    (←requireProof "EH width").down,(←requireProof "PH width").down,(←requireProof "SH width").down,
    (←requireProof "names index").down,(←requireProof "PHT in source").down,(←requireProof "SHT in source").down⟩⟩

def onSource (v : View) (src : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (seen : view src = .ok v) : Except String (PLift (Geometry v src p ∧ SectionPlacement v src p pool)) := do
  let placement : PLift (SectionPlacement v src p pool) :=
    ⟨⟨(←requireProof "pool section owner").down,(←requireProof "section scalar claims").down⟩⟩
  let good := (←header src).down
  let magic : PLift (src.extract 0 4 = Layout.magic) ← requireProof "magic"
  let cls : PLift (src[4]? = some 2) ← requireProof "class"
  let order : PLift (src[5]? = some 1) ← requireProof "encoding"
  let ver : PLift (src[6]? = some 1) ← requireProof "ELF version"
  let old : PLift (∀ i < sourceHeader src .shnum, let s := originalSec src i
    s .kind = 8 ∨ s .offset+s .fileSize ≤ src.size) ← requireProof "original section extents"
  have source := Except.ok.inj (seen.symm.trans (view_of_fields _ _ _ _ magic.down cls.down order.down ver.down
    rfl good (fun _ _ => rfl) (fun _ _ => rfl) old.down))
  let room : PLift (p.off+p.poolSize ≤ src.size) ← requireProof "new pool interval"
  return ⟨⟨⟨(←requireProof "format").down,magic.down,cls.down,order.down,ver.down,good,
    (←requireProof "header interval").down,(←requireProof "program field intervals").down,
    (←requireProof "section field intervals").down,planned_section_bounds placement.down source old.down room.down⟩,
    placement.down⟩⟩
end Patchelf.Research.SourceStage.Qualification
