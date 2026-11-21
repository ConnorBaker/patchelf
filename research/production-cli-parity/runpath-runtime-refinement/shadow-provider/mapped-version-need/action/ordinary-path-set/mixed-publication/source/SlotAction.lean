import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView PathVersionNeeds StoredNeeded
namespace Mixed
abbrev Aux := Nat × Nat × Nat × ByteArray

/-- Two ordered requirements at distinct slots. The second name may itself spell the new provider. -/
theorem first_slot (provider : ByteArray) (rev h1 f1 i1 h2 f2 i2 : Nat) (n1 n2 : ByteArray)
    (different : (i1 &&& 0x7fff) ≠ (i2 &&& 0x7fff)) :
    (slotMap [(provider,rev,[(h1,f1,i1,n1),(h2,f2,i2,n2)])])[i1 &&& 0x7fff]? =
      some ⟨provider,(n1,n1),h1,i1.testBit 15⟩ := by
  simp [slotMap,Std.HashMap.getElem_insert,Ne.symm different]

theorem at_import (f : Format) (names : Array (Option ByteArray)) (i : Nat)
    (data ver : ByteArray) (demandSlots : SlotMap) (r : VersionReference.Request) (n : ByteArray)
    (name : names[i]? = some (some n)) (raw : f.read ver 0 2 = ix)
    (chosen : demandSlots[ix &&& 0x7fff]? = some r)
    (defined : f.field data f.symbol 0 .link = 0)
    (kind : (f.field data f.symbol 0 .info)%16 ≤ 2)
    (global : (f.field data f.symbol 0 .info)/16 = 1)
    (visible : (f.field data f.symbol 0 .flags)%4 = 0)
    (ordinary : 1 < ix &&& 0x7fff) (nonzero : r.hash ≠ 0) :
    imported f names demandSlots i data (fun _ => .ok ver) =
      .ok (some (ix &&& 0x7fff),⟨n,f.field data f.symbol 0 .info,f.field data f.symbol 0 .flags,
        ix.testBit 15,.imported r,none⟩) := by
  simp [imported,name,raw,defined,kind,global,chosen,visible,ordinary,nonzero,bind,Except.bind,pure,Except.pure]

/-- Compute the original, then the expected requested binding from the same
    symbol and VERSYM record. The provider substitution need not be injective. -/
theorem source_use (f : Format) (symbols : Array (Option ByteArray)) (ordinal : Nat)
    (data ver n provider n1 n2 : ByteArray) (ps : List Names) (rev h1 f1 i1 h2 f2 i2 : Nat)
    (ns : symbols[ordinal]? = some (some n)) (raw : f.read ver 0 2 = i1)
    (different : (i1 &&& 0x7fff) ≠ (i2 &&& 0x7fff))
    (undef : f.field data f.symbol 0 .link = 0) (kind : (f.field data f.symbol 0 .info)%16 ≤ 2)
    (global : (f.field data f.symbol 0 .info)/16 = 1) (visible : (f.field data f.symbol 0 .flags)%4 = 0)
    (ordinary : 1 < i1 &&& 0x7fff) (nz : h1 ≠ 0) :
    let slots := fun own => slotMap [(own,rev,[(h1,f1,i1,n1),(h2,f2,i2,n2)])]
    let read := fun own => imported f symbols (slots own) ordinal data (fun _ => .ok ver)
    ∃ before after : Import,
      read provider = .ok (some (i1 &&& 0x7fff),before) ∧
      read (rename ps provider) = .ok (some (i1 &&& 0x7fff),after) ∧
      before.name = n ∧
      before.binding = .imported ⟨provider,(n1,n1),h1,i1.testBit 15⟩ ∧
      after = {before with binding := .imported ⟨rename ps provider,(n1,n1),h1,i1.testBit 15⟩} := by
  dsimp only
  have selected := fun own => at_import f symbols ordinal data ver _ _ n ns raw
    (first_slot own rev h1 f1 i1 h2 f2 i2 n1 n2 different) undef kind global visible ordinary nz
  exact ⟨_,_,selected provider,selected _,rfl,rfl,rfl⟩
end Mixed
#print axioms Mixed.source_use
