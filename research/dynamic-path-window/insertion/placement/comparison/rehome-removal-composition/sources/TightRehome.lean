import RehomeRemovalOutput
namespace ElfDenotation.RehomeRemoval
open Growth LocalRoles RoleCore DirectBoundary NameOnly.RuntimeCore RuntimeSymbolBindings
open UsefulConstruction RuntimeTrailingRemoval SharedDynamicFormat

/-- Insufficient room for a new active row plus its terminator, measured on the current file. -/
def tight (b : Boundary src) := b.image.layout.program.fileSize.val < (b.image.dynamic.rows.length+2)*16

theorem noPool (b : Boundary src) (noSlot : tight b) : ¬ SymbolRunpathChoice.Useful src text := by
  intro ⟨c,usable⟩
  rcases usable with stored|fresh
  · obtain ⟨⟨old,_,_,_,source,room,_⟩,_⟩ := stored
    cases Except.ok.inj (b.readback.symm.trans source)
    exact (Nat.not_le_of_lt noSlot) room.pt
  · obtain ⟨o,h,ps,p,owner,last,head,prog,de,which,g,_⟩ := fresh
    have stages := source_row_stages b
    cases Except.ok.inj (head.symm.trans stages.1)
    cases Except.ok.inj (prog.symm.trans b.programsRead)
    have ownerEq : owner = b.image.layout.program := by simpa using which.symm.trans b.image.layout.programSelected
    have rowEq := Except.ok.inj ((decode_sound owners de).1.symm.trans stages.2.1)
    have cap := g.capacity
    rw [ownerEq,rowEq] at cap
    dsimp [tight] at noSlot
    omega

theorem pool_rejected (b : Boundary src) (noSlot : tight b) : ∃ msg, SymbolRunpathChoice.set src text = .error msg := by
  cases h : SymbolRunpathChoice.set src text with
  | error e => exact ⟨e,rfl⟩
  | ok r => exact False.elim (noPool b noSlot r.useful)
end ElfDenotation.RehomeRemoval
