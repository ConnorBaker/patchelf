import Projection
import HeaderUpdateReadback

namespace ElfDenotation.Growth.FormatSpec
open ScalarDescriptionProbe

def ProgramFields.reoffset (p : ProgramFields cls) (offset : Word cls) : ProgramFields cls :=
  { p with offset := offset }


private theorem program_schema (format : Format)
    (raw : Fin (rowSize (program format.cls)) → UInt8) :
    Schema.interpret format.order (program format.cls) raw =
      (programValuesEquiv format.cls).symm (programInterpret format raw) :=
  ((programValuesEquiv format.cls).symm_apply_apply _).symm

private theorem readProgram_raw (format : Format) (source : Buffer) (base : Nat)
    (fits : (⟨base⟩ : Span (rowSize (program format.cls))).Fits source) :
    ((readProgram format base).run source).value = .ok (programInterpret format
      ((⟨base⟩ : Span (rowSize (program format.cls))).field source fits |>.getBytes source.bytes)) := by
  simp only [readProgram,Schema.readRow,GrowRead.value_bind]
  rw [GrowRead.readSpan_field _ source fits]
  rfl

private theorem program_ext (fresh desired : ProgramFields .elf64)
    (fields : ∀ slot, Schema.lookup (program .elf64) ((programValuesEquiv .elf64).symm fresh) slot =
      Schema.lookup (program .elf64) ((programValuesEquiv .elf64).symm desired) slot) : fresh = desired := by
  cases fresh
  cases desired
  congr 1
  · exact Fin.ext (Option.some.inj (fields .kind))
  · exact Fin.ext (Option.some.inj (fields .flags))
  · exact Fin.ext (Option.some.inj (fields .offset))
  · exact Fin.ext (Option.some.inj (fields .address))
  · exact Fin.ext (Option.some.inj (fields .physicalAddress))
  · exact Fin.ext (Option.some.inj (fields .fileSize))
  · exact Fin.ext (Option.some.inj (fields .memorySize))
  · exact Fin.ext (Option.some.inj (fields .alignment))

/-- Actual emitted row: only its source-owned p_offset field changes. -/
theorem readProgram_isolatedEmit (p : IsolatedLoad.Placement original edited budget)
    (order : ByteOrder) (base : Nat) (old : ProgramFields .elf64)
    (fits : (⟨base⟩ : Span (rowSize (program .elf64))).Fits original)
    (observed : ((readProgram ⟨.elf64,order⟩ base).run original).value = .ok old)
    (selected : IsolatedLoad.OffsetUpdate original.size) (member : selected ∈ p.updates)
    (atOffset : selected.atByte = base+8)
    (apart : p.updates.Pairwise (fun a b => a.atByte+8 ≤ b.atByte ∨ b.atByte+8 ≤ a.atByte))
    (otherWrites : ∀ u ∈ p.updates, u ≠ selected →
      u.atByte+8 ≤ base ∨ base+56 ≤ u.atByte) :
    ((readProgram ⟨.elf64,order⟩ base).run (IsolatedLoad.emit order p)).value =
      .ok (old.reoffset selected.value.toFin) := by
  classical
  let row : Span (rowSize (program .elf64)) := ⟨base⟩
  let raw := (row.field original fits).getBytes original.bytes
  let target := IsolatedLoad.emit order p
  have targetFits : row.Fits target := by
    change base+56 ≤ p.sink+p.width
    have : base+56 ≤ original.size := fits
    have := p.placed
    omega
  let freshRaw := (row.field target targetFits).getBytes target.bytes
  let fresh := programInterpret ⟨.elf64,order⟩ freshRaw
  have sourceDecoded : ((readProgram ⟨.elf64,order⟩ base).run original).value =
      .ok (programInterpret ⟨.elf64,order⟩ raw) := by
    simpa only [raw,row] using readProgram_raw ⟨.elf64,order⟩ original base fits
  have oldEq : programInterpret ⟨.elf64,order⟩ raw = old :=
    Except.ok.inj (sourceDecoded.symm.trans observed)
  have targetDecoded := readProgram_raw ⟨.elf64,order⟩ target base targetFits
  have freshEq : fresh = old.reoffset selected.value.toFin := by
    apply program_ext
    intro slot
    cases found : locate (program .elf64) slot with
    | none =>
      cases slot <;> simp_all [program,locate,Schema.lookup,programValuesEquiv]
    | some field =>
      have projected := Schema.lookup_interpret order (program .elf64) slot field found freshRaw
      rw [program_schema ⟨.elf64,order⟩] at projected
      change Schema.lookup (program .elf64) ((programValuesEquiv .elf64).symm fresh) slot = _ at projected
      rw [projected]
      by_cases isOffset : slot = .offset
      · subst slot
        have fieldEq : field = ⟨8,8⟩ := Option.some.inj (found.symm.trans (by rfl))
        subst field
        have wire := IsolatedLoad.selected_offset_bytes (order := order) p selected member apart
        have codec : (scalar64 order).symm selected.value =
            (scalar order 8).symm (selected.value.toFin : Word .elf64) := by rfl
        rw [codec,atOffset] at wire
        have bytes : (fun i : Fin 8 => freshRaw ⟨8+i.val,by have := i.isLt; change 8+i.val<56; omega⟩) =
            (scalar order 8).symm selected.value.toFin := by
          funext i
          have bound : base+(8+i.val) < target.size := by
            have : base+56 ≤ target.size := targetFits
            have := i.isLt
            omega
          have hit := wire i
          change target.byte (base+8+i.val) = _ at hit
          simpa only [freshRaw,row,Span.field,Field.getBytes,Field.index,Buffer.byte,
            Nat.add_assoc,bound,↓reduceDIte] using hit
        change some ((scalar order 8 _).val) = some selected.value.toNat
        rw [bytes,Equiv.apply_symm_apply]
        rfl
      · have fieldApart : field.offset+field.width ≤ 8 ∨ 16 ≤ field.offset := by
          cases slot <;> dsimp [program,locate,wordBytes] at found <;> cases found <;>
            first | contradiction | decide
        have bounds := locate_bounds (program .elf64) slot field found
        have sourceProjected := Schema.lookup_interpret order (program .elf64) slot field found raw
        rw [program_schema ⟨.elf64,order⟩,oldEq] at sourceProjected
        have bytes : (fun i : Fin field.width => freshRaw ⟨field.offset+i.val,by have := i.isLt; omega⟩) =
            (fun i : Fin field.width => raw ⟨field.offset+i.val,by have := i.isLt; omega⟩) := by
          funext i
          have originalBound : base+(field.offset+i.val) < original.size := by
            have : base+rowSize (program .elf64) ≤ original.size := fits
            have := i.isLt
            omega
          have targetBound : base+(field.offset+i.val) < target.size := by
            have : base+rowSize (program .elf64) ≤ target.size := targetFits
            have := i.isLt
            omega
          have retained := IsolatedLoad.retained_byte (order := order) p originalBound (by
            intro u hu
            by_cases same : u=selected
            · subst u; rw [atOffset]; have := i.isLt; omega
            · have := otherWrites u hu same; have := i.isLt
              change field.offset+field.width ≤ 56 at bounds
              omega)
          change target.byte (base+(field.offset+i.val)) = _ at retained
          simpa only [raw,freshRaw,row,Span.field,Field.getBytes,Field.index,Buffer.byte,
            originalBound,targetBound,↓reduceDIte] using retained
        rw [bytes,← sourceProjected]
        cases slot <;> try contradiction
        all_goals rfl
  have decoded : ((readProgram ⟨.elf64,order⟩ base).run target).value = .ok fresh := by
    simpa only [fresh,freshRaw,row] using targetDecoded
  rw [freshEq] at decoded
  exact decoded

end ElfDenotation.Growth.FormatSpec
