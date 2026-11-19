import StaticSourceSites
import SectionPointGeometry
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open NameOnly.RuntimeCore NamedSectionTable SharedDocument

def symbolRole (base : Nat) (v : Option UInt64) (j : Fin 24) : Option (Nat × Nat) :=
  if 8 ≤ j.val ∧ j.val < 16 then v.map (fun word => (base+8,word.toNat)) else none

theorem symbol_wire (o : ByteOrder) (cell : Cell) (base : Nat) (v : Option UInt64) (j : Fin 24) :
    (edit o v cell).raw o j = demandByte o (cell.raw o j) (base+j.val) (symbolRole base v j) := by
  have hi := j.isLt
  obtain ⟨k,hk⟩ := j
  cases v with
  | none =>
    simp [symbolRole,demandByte]
    rfl
  | some v =>
    by_cases h : k < 4
    · have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> rfl
    · let t : Fin 20 := ⟨k-4,by omega⟩
      have idx : (⟨k,hk⟩ : Fin 24) = ⟨4+t.val,by have := t.isLt; omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [idx]
      have suffix (c : Cell) : c.raw o ⟨4+t.val,by have := t.isLt; omega⟩ = c.rest t :=
        congrFun (congrArg Prod.snd (c.raw_fields (order:=o))) t
      rw [suffix,suffix]
      unfold edit symbolRole
      dsimp only
      split <;> rename_i range
      · rw [ite_eq_left (by omega),Option.map_some]
        simp only [demandByte,UInt64.ofNat_toNat]
        apply congrArg ((scalar64 o).symm v)
        apply Fin.ext
        change t.val-4 = ((base+(4+t.val))-(base+8))%8
        omega
      · rw [ite_eq_right (by omega)]
        rfl

theorem old_cell_wire (old : readCells src o pool size base count = .ok cells)
    (fits : base+count*24 ≤ src.size) (i : Fin cells.length) (j : Fin 24) :
    cells[i].raw o j = src.byte (base+i.val*24+j.val) := by
  have len : count = cells.length := by simpa using (List.mapM_eq_ok_iff_forall₂.mp old).length_eq
  have read := (readCell_observed (SelectedSymbols.cell_observed old i)).1
  have hi := i.isLt
  have bound : base+i.val*24+24 ≤ src.size := by omega
  rw [GrowRead.readSpan_field _ _ bound] at read
  have point := congrFun (Except.ok.inj read) j
  have valid : base+i.val*24+j.val < src.size := by have := j.isLt; omega
  simpa only [Buffer.byte,dite_eq_left valid,Field.getBytes,Field.index,Span.field] using point.symm
end ElfDenotation.TypedGapInsertion.StaticSites
