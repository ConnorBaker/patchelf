import SymbolDataFrame
import SharedPoolReadback

namespace ElfDenotation.LocalRoles.SymbolObservation
open Growth Growth.FormatSpec ScalarDescriptionProbe UsefulConstruction RoleCore

/-- Only the 4-byte st_name and its CString contribute to semanticName.
Both readers still require all 24 bytes of the cell to exist. -/
theorem name_lane (source target : Buffer) (order : ByteOrder)
    (oldBase oldSize newBase newSize oldOff newOff : Nat) (cell : Cell)
    (read : readCell source order oldBase oldSize oldOff = .ok cell)
    (newFit : newOff+24 ≤ target.size)
    (lane : ∀ i : Fin 4, target.byte (newOff+i.val) = source.byte (oldOff+i.val))
    (name : readText target newBase newSize cell.nameIndex.toNat = .ok cell.text) :
    ∃ fresh, readCell target order newBase newSize newOff = .ok fresh ∧
      fresh.semanticName = cell.semanticName := by
  obtain ⟨raw,_⟩ := readCell_observed read
  have fit : oldOff+24 ≤ source.size := by
    by_contra h
    simp [GrowRead.readSpan,Span.Fits,h] at raw
  let bytes : Bytes 24 := fun i => target.byte (newOff+i.val)
  have oldWire : (fun i : Fin 24 => source.byte (oldOff+i.val)) = cell.raw order := by
    simpa only [GrowRead.readSpan,Span.Fits,fit,ite_true,Except.ok.injEq] using raw
  have index : (rowEquiv order bytes).1 = cell.nameIndex := by
    change scalar32 order (fun i => target.byte (newOff+i.val)) = cell.nameIndex
    rw [show (fun i : Fin 4 => target.byte (newOff+i.val)) = (fun i => source.byte (oldOff+i.val)) from funext lane]
    convert cell.raw_prefix (order:=order) using 2
    funext i
    exact congrFun oldWire ⟨i.val,by have := i.isLt; omega⟩
  refine ⟨⟨cell.nameIndex,(rowEquiv order bytes).2,cell.text⟩,?_,rfl⟩
  unfold readCell
  simp only [GrowRead.readSpan,Span.Fits,newFit,ite_true,Bind.bind,Except.bind]
  change (do let text ← readText target newBase newSize (rowEquiv order bytes).1.toNat
             pure (Cell.mk (rowEquiv order bytes).1 (rowEquiv order bytes).2 text)) = _
  rw [index,name]
  rfl
end ElfDenotation.LocalRoles.SymbolObservation
