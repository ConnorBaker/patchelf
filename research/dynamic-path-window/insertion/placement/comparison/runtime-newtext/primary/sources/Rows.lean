import Format
import GrowthReadLaws

/- Generic row interpretation from the SAME class-indexed field declaration.
   No ELF-specific decoder/encoder pair is introduced. The emitted direction
   is the inverse of this composed equivalence. PHT placement must additionally
   prove that the actual header selector points to the emitted row/table. -/
namespace ElfDenotation.Growth.FormatSpec
open ScalarDescriptionProbe SharedDefinitionProbe

namespace Schema

def Values : Schema → Type
  | [] => PUnit
  | (_,width)::rest => Fin (256^width) × Values rest

def lookup : (schema : Schema) → Values schema → Slot → Option Nat
  | [], _, _ => none
  | (label,_)::rest, values, wanted =>
    if label = wanted then some values.1.val else lookup rest values.2 wanted

/-- A checked update of one named scalar. Width is selected by the schema. -/
def replace : (schema : Schema) → Values schema → Slot → Nat → Option (Values schema)
  | [], _, _, _ => none
  | (label,width)::rest, values, wanted, value =>
    if label = wanted then
      if fits : value < 256^width then some (⟨value,fits⟩,values.2) else none
    else (replace rest values.2 wanted value).map (values.1,·)

theorem replace_lookup (schema : Schema) (before after : Values schema)
    (wanted : Slot) (value : Nat) (success : replace schema before wanted value = some after) :
    lookup schema after wanted = some value := by
  induction schema with
  | nil => cases success
  | cons entry rest ih =>
    rcases entry with ⟨label,width⟩
    simp only [replace] at success
    split at success
    next same =>
      split at success
      next fits => cases success; simp [lookup,same]
      next noFits => cases success
    next different =>
      cases update : replace rest before.2 wanted value with
      | none => simp only [update,Option.map] at success; cases success
      | some tail =>
        simp only [update,Option.map] at success
        cases success
        simpa [lookup,different] using ih before.2 tail (by exact update)

theorem replace_frame (schema : Schema) (before after : Values schema)
    (wanted observed : Slot) (value : Nat) (different : observed ≠ wanted)
    (success : replace schema before wanted value = some after) :
    lookup schema after observed = lookup schema before observed := by
  induction schema with
  | nil => cases success
  | cons entry rest ih =>
    rcases entry with ⟨label,width⟩
    simp only [replace] at success
    split at success
    next same =>
      have notObserved : label ≠ observed := by simpa [same] using Ne.symm different
      split at success
      next fits => cases success; simp [lookup,notObserved]
      next noFits => cases success
    next notWanted =>
      cases update : replace rest before.2 wanted value with
      | none => simp only [update,Option.map] at success; cases success
      | some tail =>
        simp only [update,Option.map] at success
        cases success
        simp only [lookup]
        split
        · rfl
        · exact ih before.2 tail update

def interpret (order : ByteOrder) : (schema : Schema) →
    (Fin (rowSize schema) → UInt8) ≃ Values schema
  | [] => (show (Fin 0 → UInt8) ≃ PUnit from Equiv.ofUnique _ _)
  | (_,width)::rest =>
    (Equiv.arrowCongr (finCongr (by simp [rowSize,Description.width]))
      (Equiv.refl UInt8)).trans <|
    (Description.pair (.opaque width) (.opaque (rowSize rest))).interpret |>.trans <|
      Equiv.prodCongr (scalar order width) (interpret order rest)

theorem wire_roundtrip (order : ByteOrder) (schema : Schema)
    (bytes : Fin (rowSize schema) → UInt8) :
    (interpret order schema).symm (interpret order schema bytes) = bytes :=
  (interpret order schema).symm_apply_apply bytes

theorem values_roundtrip (order : ByteOrder) (schema : Schema)
    (values : Values schema) :
    interpret order schema ((interpret order schema).symm values) = values :=
  (interpret order schema).apply_symm_apply values

theorem interpret_head (order : ByteOrder) (label : Slot) (width : Nat)
    (rest : Schema) (bytes : Fin (rowSize ((label,width)::rest)) → UInt8) :
    (interpret order ((label,width)::rest) bytes).1 =
      scalar order width (fun i => bytes ⟨i.val, by
        have := i.isLt
        simp only [rowSize,List.map_cons,List.sum_cons]
        omega⟩) := by rfl

theorem interpret_tail (order : ByteOrder) (label : Slot) (width : Nat)
    (rest : Schema) (bytes : Fin (rowSize ((label,width)::rest)) → UInt8) :
    (interpret order ((label,width)::rest) bytes).2 =
      interpret order rest (fun i => bytes ⟨width+i.val, by
        have := i.isLt
        simp only [rowSize] at this
        simp only [rowSize,List.map_cons,List.sum_cons]
        omega⟩) := by rfl

def readRow (order : ByteOrder) (schema : Schema) (offset : Nat) :
    GrowRead (Values schema) := do
  let bytes ← GrowRead.readSpan (⟨offset⟩ : Span (rowSize schema))
  return interpret order schema bytes

theorem readRow_support (order : ByteOrder) (schema : Schema) (offset : Nat)
    (buffer : Buffer) (i : Nat)
    (member : i ∈ ((readRow order schema offset).run buffer).support) :
    offset ≤ i ∧ i < offset+rowSize schema := by
  by_cases fits : (⟨offset⟩ : Span (rowSize schema)).Fits buffer
  · simp only [readRow,Bind.bind,GrowRead.bind,GrowRead.bindRun,GrowRead.readSpan,
      fits,↓reduceIte] at member
    change i ∈ (List.finRange (rowSize schema)).map (fun j => offset+j.val) ++ [] at member
    rw [List.append_nil] at member
    obtain ⟨j,_,same⟩ := List.mem_map.mp member
    have := j.isLt
    omega
  · simp [readRow,Bind.bind,GrowRead.bind,GrowRead.bindRun,GrowRead.readSpan,fits] at member

def emitRow (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : Values schema) : Buffer :=
  source.appendBytes (List.ofFn ((interpret order schema).symm values))

theorem emitRow_size (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : Values schema) :
    (emitRow order schema source values).size = source.size+rowSize schema := by
  simp [emitRow]

theorem emitRow_prefix (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : Values schema) (i : Nat) (inside : i < source.size) :
    (emitRow order schema source values).byte i = source.byte i :=
  source.appendBytes_byte _ i inside

/-- Actual freshly executed row interpretation at the new file offset. This
is stronger than retaining the source tuple, but is not yet ELF header selection. -/
theorem readRow_emitRow (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : Values schema) :
    ((readRow order schema source.size).run (emitRow order schema source values)).value =
      .ok values := by
  have fits : (⟨source.size⟩ : Span (rowSize schema)).Fits
      (emitRow order schema source values) := by simp [Span.Fits,emitRow]
  have raw : ((GrowRead.readSpan (⟨source.size⟩ : Span (rowSize schema))).run
      (emitRow order schema source values)).value =
      .ok ((interpret order schema).symm values) := by
    rw [GrowRead.readSpan_field _ _ fits]
    congr 1
    funext i
    have after : ¬source.size+i.val < source.size := by omega
    simp [emitRow,Span.field,Field.getBytes,Field.index,Buffer.appendBytes,after]
  simp only [readRow, GrowRead.value_bind]
  rw [raw]
  change Except.ok (interpret order schema ((interpret order schema).symm values)) =
    Except.ok values
  rw [values_roundtrip]

/-- The same observation law for replacing a bounded existing row. -/
theorem readRow_update (order : ByteOrder) (schema : Schema) (source : Buffer)
    (span : Span (rowSize schema)) (fits : span.Fits source)
    (values : Values schema) :
    ((readRow order schema span.offset).run
      (span.update source fits ((interpret order schema).symm values))).value =
      .ok values := by
  simp only [readRow, GrowRead.value_bind]
  rw [GrowRead.readSpan_update span source fits]
  change Except.ok (interpret order schema ((interpret order schema).symm values)) =
    Except.ok values
  rw [values_roundtrip]

def emitRows (order : ByteOrder) (schema : Schema) :
    Buffer → List (Values schema) → Buffer
  | source, [] => source
  | source, value::rest => emitRows order schema (emitRow order schema source value) rest

theorem emitRows_size (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : List (Values schema)) :
    (emitRows order schema source values).size = source.size+values.length*rowSize schema := by
  induction values generalizing source with
  | nil => simp [emitRows]
  | cons value rest ih => simp [emitRows,ih,emitRow_size,Nat.add_mul]; omega

theorem replay_emitRows (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : List (Values schema)) (reader : GrowRead α) (result : α)
    (success : (reader.run source).value = .ok result) :
    reader.run (emitRows order schema source values) = reader.run source := by
  induction values generalizing source with
  | nil => rfl
  | cons value rest ih =>
    have first := reader.replay_appendBytes source
      (List.ofFn ((interpret order schema).symm value)) result success
    change reader.run (emitRows order schema (emitRow order schema source value) rest) = _
    rw [ih _ (by simpa only [emitRow] using first.symm ▸ success)]
    exact first

/-- Every actual newly emitted table row is rediscovered at its computed slot.
This is a table constructor law; the ELF header-selector link is separate. -/
theorem readRow_emitRows (order : ByteOrder) (schema : Schema) (source : Buffer)
    (values : List (Values schema)) (index : Fin values.length) :
    ((readRow order schema (source.size+index.val*rowSize schema)).run
      (emitRows order schema source values)).value = .ok values[index.val] := by
  induction values generalizing source with
  | nil => exact Fin.elim0 index
  | cons value rest ih =>
    cases index using Fin.cases with
    | zero =>
      have first := readRow_emitRow order schema source value
      have replay := replay_emitRows order schema (emitRow order schema source value) rest
        (readRow order schema source.size) value first
      simpa only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,emitRows,List.getElem_cons_zero]
        using congrArg Outcome.value replay |>.trans first
    | succ i =>
      have tail := ih (emitRow order schema source value) i
      simpa [emitRow_size,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,emitRows]
        using tail

#print axioms interpret
#print axioms readRow_emitRow
#print axioms readRow_update
#print axioms readRow_emitRows
end Schema
end ElfDenotation.Growth.FormatSpec
