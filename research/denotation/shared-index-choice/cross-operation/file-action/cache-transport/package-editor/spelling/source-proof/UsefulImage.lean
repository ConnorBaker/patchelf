import WordSource
open Patchelf Elf ClassView StoredNeeded OriginalComparison.ModeImage
namespace UsefulImage

private def require (p : Prop) [Decidable p] (label : String) : Except String (PLift p) :=
  if hp : p then .ok ⟨hp⟩ else .error label

instance (src : ByteArray) (ws : Words) (h : ElfHeader) : Decidable (Resource src ws h) := by
  unfold Resource
  infer_instance

/-- Only affected original section payloads are projected through the assignments.
    Header, program and section coordinates all come from the source. -/
def qualify (src : ByteArray) (ws : Words) : Except String (NeededWord.Reopen src ws) := do
  let ⟨h,hh⟩ ← (marked ((Parse.parseHeader src).mapError (fun _ => "original header")))
  have header : Parse.parseHeader src = .ok h := by
    cases hd : Parse.parseHeader src <;> simp_all [Except.mapError]
  let before := NeededWord.original src h
  let after := model src ws h
  let ⟨orig⟩ ← require before.IsValid "original typed ELF"
  let ⟨pair,hp⟩ ← marked ((declaredSectionSupport src before).mapError (fun _ => "original declared sections"))
  let ⟨good⟩ ← require (pair = (true,true)) "declared original overlaps"
  have support : declaredSectionSupport src before = .ok (true,true) := by
    cases hs : declaredSectionSupport src before <;> simp_all [Except.mapError]
  let ⟨head⟩ ← require (Licensed src ws [⟨0,64⟩]) "ELF header"
  let ⟨ph⟩ ← require (∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]) "program headers"
  let ⟨sh⟩ ← require (∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k]) "section headers"
  let ⟨areas⟩ ← require (Resource src ws h) "original section extents"
  let ⟨load⟩ ← require after.IsLoadable "projected typed layout"
  let ⟨covered⟩ ← require after.sectionFileInSomePtLoad "projected LOAD coverage"
  let frames : Frames src ws h := ⟨head,ph,sh⟩
  have first : parseImage src = .ok before := by unfold parseImage; rw [header]; rfl
  have projected := image (show Licensed src ws [] from ⟨head.1, by simp⟩) frames areas header
  have opened := NeededWord.parse_typed first orig
  have reopened := NeededWord.parse_typed projected load.toIsValid
  have tables := frames.tables.2.2
  return ⟨_,_,opened,reopened,
    NeededWord.validate_typed reopened rfl rfl emit_size tables support load covered,
    NeededWord.owner_eq rfl rfl tables⟩

end UsefulImage
