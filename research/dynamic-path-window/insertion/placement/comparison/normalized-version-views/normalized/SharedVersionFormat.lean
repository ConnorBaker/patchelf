import SharedRowFormat
import CanonicalTable
namespace ElfDenotation.SharedFormat.Versions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore
open LocalRoles.VersionNeed
open LocalRoles.VersionNeed.Reconstruction

/-- Keys describe reference uses, not an independently maintained field-position table. -/
inductive Ref where
  | filename | auxName | auxCount | headAux | nextNeed | nextAux
  deriving DecidableEq, BEq

def needDecl : RowDecl Ref :=
  [(.version,2,.literal 1),(.info,2,.reference .auxCount),(.name,4,.reference .filename),
    (.offset,4,.reference .headAux),(.link,4,.reference .nextNeed)]
def auxDecl : RowDecl Ref :=
  [(.value,4,.keep),(.flags,2,.keep),(.info,2,.keep),
    (.name,4,.reference .auxName),(.link,4,.reference .nextAux)]
abbrev NeedValues := Schema.Values needDecl.schema
abbrev AuxValues := Schema.Values auxDecl.schema
instance : DecidableEq NeedValues := by
  change DecidableEq (Fin (256^2) × Fin (256^2) × Fin (256^4) × Fin (256^4) × Fin (256^4) × PUnit)
  infer_instance
instance : DecidableEq AuxValues := by
  change DecidableEq (Fin (256^4) × Fin (256^2) × Fin (256^2) × Fin (256^4) × Fin (256^4) × PUnit)
  infer_instance

def needRef (row : NeedValues) (ref : Ref) := referenceValue (needDecl.references row) ref
def auxRef (row : AuxValues) (ref : Ref) := referenceValue (auxDecl.references row) ref

structure Window where
  offset : Nat
  size : Nat
  deriving DecidableEq

/-- Wire residuals, texts and coordinates have no source Buffer or source-read proof index. -/
structure AuxRecord where
  coordinate : Nat
  residual : AuxValues
  label : Text
  deriving DecidableEq
structure NeedRecord where
  coordinate : Nat
  residual : NeedValues
  filename : Text
  aux : List AuxRecord
  deriving DecidableEq

def AuxRecord.raw (entry : AuxRecord) : Reader.AuxRaw :=
  ⟨entry.residual.1,entry.residual.2.1,entry.residual.2.2.1,
    entry.residual.2.2.2.1,entry.residual.2.2.2.2.1⟩
def NeedRecord.raw (entry : NeedRecord) : Reader.NeedRaw :=
  ⟨entry.residual.1,entry.residual.2.1,entry.residual.2.2.1,
    entry.residual.2.2.2.1,entry.residual.2.2.2.2.1⟩
def AuxRecord.meaning (entry : AuxRecord) : Aux :=
  ⟨entry.label,UInt32.ofNat entry.raw.hash.val,UInt16.ofNat entry.raw.flags.val,
    UInt16.ofNat entry.raw.other.val⟩
def NeedRecord.meaning (entry : NeedRecord) : Need :=
  ⟨entry.filename,UInt16.ofNat entry.raw.revision.val,entry.aux.map AuxRecord.meaning⟩

/-- Generic positive-relative chain traversal; counts never truncate the walk. -/
def walk (step : Nat → Nat → Except String (α × Nat))
    (offset remaining : Nat) : Except String (List α) := do
  if _enough : 16 ≤ remaining ∧ offset+16 ≤ 2^64 then
    let entry ← step offset remaining
    if _terminal : entry.2 = 0 then return [entry.1]
    else if _forward : entry.2 < remaining then
      let rest ← walk step (offset+entry.2) (remaining-entry.2)
      return entry.1::rest
    else throw "relative version link leaves current window"
  else throw "version record exceeds current window or wraps"
termination_by remaining

def auxStep (source : Buffer) (order : ByteOrder) (pool : Window)
    (offset _remaining : Nat) : Except String (AuxRecord × Nat) := do
  let row ← auxDecl.read source order offset
  let index ← auxRef row .auxName
  let label ← readText source pool.offset pool.size index
  let next ← auxRef row .nextAux
  return (⟨offset,row,label⟩,next)
def readAux (source : Buffer) (order : ByteOrder) (pool : Window) (offset remaining : Nat) :=
  walk (auxStep source order pool) offset remaining

def needStep (source : Buffer) (order : ByteOrder) (pool : Window)
    (offset remaining : Nat) : Except String (NeedRecord × Nat) := do
  let row ← needDecl.read source order offset
  let index ← needRef row .filename
  let filename ← readText source pool.offset pool.size index
  let first ← needRef row .headAux
  let aux ← if first = 0 then throw "zero required auxiliary reference"
    else if first < remaining then readAux source order pool (offset+first) (remaining-first)
    else throw "auxiliary head leaves current window"
  let next ← needRef row .nextNeed
  return (⟨offset,row,filename,aux⟩,next)
def readNeeds (source : Buffer) (order : ByteOrder) (pool area : Window) :=
  walk (needStep source order pool) area.offset area.size

def countsAgree (entries : List NeedRecord) : Bool := entries.all fun entry =>
  decide (needRef entry.residual .auxCount = .ok entry.aux.length)

def decode (source : Buffer) (order : ByteOrder) (pool area : Window)
    (declaredCount : Nat) : Except String (List NeedRecord) := do
  let entries ← readNeeds source order pool area
  require (0 < declaredCount && entries.length == declaredCount && countsAgree entries)
    "declared count disagrees with complete version chain"
  return entries

/-- Runtime and section windows remain distinct; both execute the SAME declaration/grammar. -/
def decodeViews (source : Buffer) (order : ByteOrder) (runtimePool runtimeArea sectionPool sectionArea : Window)
    (declaredCount : Nat) : Except String (List NeedRecord × List NeedRecord) := do
  let runtime ← decode source order runtimePool runtimeArea declaredCount
  let sectionRows ← decode source order sectionPool sectionArea declaredCount
  require (runtime.map NeedRecord.meaning == sectionRows.map NeedRecord.meaning) "runtime and section version declarations disagree"
  return (runtime,sectionRows)
def decodeBoth (source : Buffer) (order : ByteOrder) (runtimePool runtimeArea sectionPool sectionArea : Window)
    (declaredCount : Nat) : Except String (List NeedRecord) :=
  Prod.fst <$> decodeViews source order runtimePool runtimeArea sectionPool sectionArea declaredCount
/-- Local equations for a canonical chain; widths and payloads are computed data. -/
def BlockSteps (step : Nat → Nat → Except String (α × Nat))
    (offset remaining : Nat) : List (α × Nat) → Prop
  | [] => True
  | (entry,width)::rest => 16 ≤ width ∧
      step offset remaining = .ok (entry,if rest.isEmpty then 0 else width) ∧
      BlockSteps step (offset+width) (remaining-width) rest

def blockBytes (blocks : List (α × Nat)) : Nat := (blocks.map Prod.snd).sum

/-- A right inverse law of the actual walker, not a second traversal. -/
theorem walk_blocks (blocks : List (α × Nat)) (nonempty : blocks ≠ [])
    (steps : BlockSteps step offset remaining blocks)
    (room : blockBytes blocks ≤ remaining) (numeric : offset+remaining ≤ 2^64) :
    walk step offset remaining = .ok (blocks.map Prod.fst) := by
  induction blocks generalizing offset remaining with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail ih =>
    rcases head with ⟨entry,width⟩
    obtain ⟨widthMin,headStep,tailSteps⟩ := steps
    have enough : 16 ≤ remaining ∧ offset+16 ≤ 2^64 := by
      simp only [blockBytes,List.map_cons,List.sum_cons] at room
      omega
    rw [walk,dite_eq_left enough,headStep]
    dsimp only [Bind.bind,Except.bind]
    cases tail with
    | nil => simp [Pure.pure,Except.pure]
    | cons next rest =>
      have tailPositive : 0 < blockBytes (next::rest) := by
        obtain ⟨nextMin,_,_⟩ := tailSteps
        simp only [blockBytes,List.map_cons,List.sum_cons]
        omega
      have forward : width < remaining := by
        simp only [blockBytes,List.map_cons,List.sum_cons] at room tailPositive
        omega
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
      rw [dite_eq_right (show width ≠ 0 by omega),dite_eq_left forward]
      rw [ih (by simp) tailSteps (by
        simp only [blockBytes,List.map_cons,List.sum_cons] at room ⊢; omega) (by omega)]
      rfl

def auxBlocks (offset : Nat) : List AuxPlan → List (AuxRecord × Nat)
  | [] => []
  | head::tail => (⟨offset,auxValues (head.row tail.isEmpty),head.text⟩,16) ::
      auxBlocks (offset+16) tail

def needBlocks (offset : Nat) : List NeedPlan → List (NeedRecord × Nat)
  | [] => []
  | head::tail =>
      (⟨offset,needValues (head.row tail.isEmpty),head.filename,
        (auxBlocks (offset+16) head.aux).map Prod.fst⟩,16*(1+head.aux.length)) ::
      needBlocks (offset+16*(1+head.aux.length)) tail

@[simp] theorem auxBlocks_bytes (entries : List AuxPlan) :
    blockBytes (auxBlocks offset entries) = 16*entries.length := by
  induction entries generalizing offset with
  | nil => rfl
  | cons head tail ih =>
    simp only [auxBlocks,blockBytes,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; simp only [List.length_cons]; omega

@[simp] theorem needBlocks_bytes (entries : List NeedPlan) :
    blockBytes (needBlocks offset entries) = tableBytes entries := by
  induction entries generalizing offset with
  | nil => rfl
  | cons head tail ih =>
    simp only [needBlocks,blockBytes,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; rfl

@[simp] theorem auxBlocks_meaning (entries : List AuxPlan) :
    ((auxBlocks offset entries).map Prod.fst).map AuxRecord.meaning = entries.map AuxPlan.meaning := by
  induction entries generalizing offset with
  | nil => rfl
  | cons head tail ih => simp only [auxBlocks,List.map_cons,ih]; rfl

@[simp] theorem needBlocks_meaning (entries : List NeedPlan) :
    ((needBlocks offset entries).map Prod.fst).map NeedRecord.meaning = entries.map NeedPlan.meaning := by
  induction entries generalizing offset with
  | nil => rfl
  | cons head tail ih => simp only [needBlocks,List.map_cons,ih,NeedRecord.meaning,auxBlocks_meaning]; rfl

@[simp] theorem auxBlocks_length (entries : List AuxPlan) :
    (auxBlocks offset entries).length = entries.length := by
  induction entries generalizing offset with
  | nil => rfl
  | cons head tail ih => simp [auxBlocks,ih]

@[simp] theorem needBlocks_length (entries : List NeedPlan) :
    (needBlocks offset entries).length = entries.length := by
  induction entries generalizing offset with
  | nil => rfl
  | cons head tail ih => simp [needBlocks,ih]


theorem aux_blocks_steps (entries : List AuxPlan)
    (rows : ∀ i : Fin (auxRows entries).length,
      ((Schema.readRow order Reader.auxSchema (offset+i.val*16)).run target).value =
        .ok (auxValues (auxRows entries)[i.val]))
    (names : ∀ entry ∈ entries, readText target pool.offset pool.size entry.raw.name.val = .ok entry.text) :
    BlockSteps (auxStep target order pool) offset remaining (auxBlocks offset entries) := by
  induction entries generalizing offset remaining with
  | nil => trivial
  | cons head tail ih =>
    have row := rows ⟨0,by simp [auxRows]⟩
    simp only [Nat.zero_mul,Nat.add_zero,auxRows,List.getElem_cons_zero] at row
    have actualRow : auxDecl.read target order offset = .ok (auxValues (head.row tail.isEmpty)) := by
      change (do
        let row ← ((Schema.readRow order Reader.auxSchema offset).run target).value
        if auxDecl.accepts row then return row else throw "declared literal mismatch") = _
      rw [row]; rfl
    have name : readText target pool.offset pool.size (head.row tail.isEmpty).name.val = .ok head.text :=
      names head (by simp)
    refine ⟨by decide,?_,ih (fun i => ?_) (fun a member => names a (by simp [member]))⟩
    · unfold auxStep
      rw [actualRow]
      simp only [Bind.bind,Except.bind]
      have refName : auxRef (auxValues (head.row tail.isEmpty)) .auxName =
          .ok (head.row tail.isEmpty).name.val := rfl
      have refNext : auxRef (auxValues (head.row tail.isEmpty)) .nextAux =
          .ok (head.row tail.isEmpty).next.val := rfl
      rw [refName]; simp only []; rw [name]; simp only []; rw [refNext]
      cases tail <;> rfl
    · have next := rows ⟨i.val+1,by simpa only [auxRows,List.length_cons] using Nat.add_lt_add_right i.isLt 1⟩
      simpa only [auxRows,List.getElem_cons_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

theorem readAux_canonical (entries : List AuxPlan) (nonempty : entries ≠ [])
    (room : 16*entries.length ≤ remaining) (numeric : offset+remaining ≤ 2^64)
    (rows : ∀ i : Fin (auxRows entries).length,
      ((Schema.readRow order Reader.auxSchema (offset+i.val*16)).run target).value =
        .ok (auxValues (auxRows entries)[i.val]))
    (names : ∀ entry ∈ entries, readText target pool.offset pool.size entry.raw.name.val = .ok entry.text) :
    readAux target order pool offset remaining = .ok ((auxBlocks offset entries).map Prod.fst) := by
  apply walk_blocks (auxBlocks offset entries)
  · cases entries with
    | nil => exact False.elim (nonempty rfl)
    | cons head tail => simp [auxBlocks]
  · exact aux_blocks_steps entries rows names
  · simpa using room
  · exact numeric

theorem need_blocks_steps (plans : List NeedPlan)
    (room : tableBytes plans ≤ remaining) (numeric : offset+remaining ≤ 2^64)
    (rows : RowsAt target order offset plans) (names : NamesAt target pool.offset pool.size plans) :
    BlockSteps (needStep target order pool) offset remaining (needBlocks offset plans) := by
  induction plans generalizing offset remaining with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨row,auxRows,tailRows⟩ := rows
    obtain ⟨name,auxNames⟩ := names head (by simp)
    have actualRow : needDecl.read target order offset = .ok (needValues (head.row tail.isEmpty)) := by
      change (do
        let row ← ((Schema.readRow order Reader.needSchema offset).run target).value
        if needDecl.accepts row then return row else throw "declared literal mismatch") = _
      rw [row]
      simp [RowDecl.accepts,needDecl,needValues,NeedPlan.row,head.revisionOne,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
    have blockRoom : 16*(1+head.aux.length) ≤ remaining := by
      simp only [tableBytes,List.map_cons,List.sum_cons] at room; omega
    have positive : 0 < head.aux.length := List.length_pos_iff.mpr head.nonempty
    have auxRead := readAux_canonical head.aux head.nonempty
      (offset := offset+16) (remaining := remaining-16) (by omega) (by omega) auxRows auxNames
    refine ⟨by omega,?_,ih (by
      simp only [tableBytes,List.map_cons,List.sum_cons] at room ⊢; omega) (by omega) tailRows
      (fun plan member => names plan (by simp [member]))⟩
    unfold needStep
    rw [actualRow]
    simp only [Bind.bind,Except.bind]
    have fileRef : needRef (needValues (head.row tail.isEmpty)) .filename = .ok head.file.val := rfl
    have auxRef : needRef (needValues (head.row tail.isEmpty)) .headAux = .ok 16 := rfl
    have nextRef : needRef (needValues (head.row tail.isEmpty)) .nextNeed =
        .ok (if tail.isEmpty then 0 else 16*(1+head.aux.length)) := by cases tail <;> rfl
    rw [fileRef]; simp only []; rw [name]; simp only []; rw [auxRef]
    simp only [show ¬ (16 : Nat) = 0 by decide,↓reduceIte]
    rw [ite_eq_left (show 16 < remaining by omega),auxRead]
    simp only []; rw [nextRef]
    cases tail <;> rfl

theorem readNeeds_canonical (plans : List NeedPlan) (nonempty : plans ≠ [])
    (room : tableBytes plans ≤ remaining) (numeric : offset+remaining ≤ 2^64)
    (rows : RowsAt target order offset plans) (names : NamesAt target pool.offset pool.size plans) :
    readNeeds target order pool ⟨offset,remaining⟩ = .ok ((needBlocks offset plans).map Prod.fst) := by
  apply walk_blocks (needBlocks offset plans)
  · cases plans with
    | nil => exact False.elim (nonempty rfl)
    | cons head tail => simp [needBlocks]
  · exact need_blocks_steps plans room numeric rows names
  · simpa using room
  · exact numeric

@[simp] theorem needBlocks_counts (plans : List NeedPlan) :
    countsAgree ((needBlocks offset plans).map Prod.fst) = true := by
  induction plans generalizing offset with
  | nil => rfl
  | cons head tail ih =>
    simp only [needBlocks,List.map_cons,countsAgree,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih⟩
    change decide (.ok head.aux.length = (.ok ((auxBlocks (offset+16) head.aux).map Prod.fst).length : Except String Nat)) = true
    simp

def AuxRecord.plan (entry : AuxRecord) : AuxPlan := ⟨entry.raw,entry.label⟩

/-- An executable preparation carries pure width/shape evidence, never target-read success. -/
structure PreparedNeed where
  record : NeedRecord
  filenameIndex : Fin (256^4)
  revision : record.raw.revision.val = 1
  nonempty : record.aux ≠ []
  countFits : record.aux.length < 256^2
  linkFits : 16*(1+record.aux.length) < 256^4

def PreparedNeed.plan (entry : PreparedNeed) : NeedPlan where
  revision := entry.record.raw.revision
  revisionOne := entry.revision
  file := entry.filenameIndex
  filename := entry.record.filename
  aux := entry.record.aux.map AuxRecord.plan
  nonempty := by
    intro empty
    have zero : entry.record.aux.length = 0 := by
      simpa only [List.length_map,List.length_nil] using congrArg List.length empty
    exact entry.nonempty (List.eq_nil_of_length_eq_zero zero)
  countFits := by simpa only [List.length_map] using entry.countFits
  linkFits := by simpa only [List.length_map] using entry.linkFits

/-- The policy evaluates semantic reference keys; field positions come solely from the declaration. -/
def needEval (entry : PreparedNeed) (last : Bool) : Ref → Nat
  | .filename => entry.filenameIndex.val
  | .auxCount => entry.record.aux.length
  | .headAux => 16
  | .nextNeed => if last then 0 else 16*(1+entry.record.aux.length)
  | _ => 0

def auxEval (entry : AuxRecord) (last : Bool) : Ref → Nat
  | .auxName => entry.raw.name.val
  | .nextAux => if last then 0 else 16
  | _ => 0

theorem instantiate_aux (entry : AuxRecord) (last : Bool) :
    auxDecl.instantiate (auxEval entry last) entry.residual =
      .ok (auxValues (entry.plan.row last)) := by
  have nameFits := entry.raw.name.isLt
  cases last <;>
    simp [RowDecl.instantiate,auxDecl,auxEval,AuxRecord.plan,AuxPlan.row,auxValues,AuxRecord.raw] at nameFits ⊢ <;> rfl

theorem instantiate_need (entry : PreparedNeed) (last : Bool) :
    needDecl.instantiate (needEval entry last) entry.record.residual =
      .ok (needValues (entry.plan.row last)) := by
  have fileFits := entry.filenameIndex.isLt
  have countFits := entry.countFits
  have linkFits := entry.linkFits
  have revision : entry.record.residual.1 = (⟨1,by decide⟩ : Fin (256^2)) := Fin.ext entry.revision
  cases last <;>
    simp [RowDecl.instantiate,needDecl,needEval,PreparedNeed.plan,NeedPlan.row,needValues,
      NeedRecord.raw,List.length_map,fileFits,countFits,linkFits,revision] <;> rfl

def emitAuxs (source : Buffer) (order : ByteOrder) : List AuxRecord → Except String Buffer
  | [] => .ok source
  | head::tail => do
      let target ← auxDecl.emit source order (auxEval head tail.isEmpty) head.residual
      emitAuxs target order tail

def emitOne (source : Buffer) (order : ByteOrder) (entry : PreparedNeed) (last : Bool) :
    Except String Buffer := do
  let target ← needDecl.emit source order (needEval entry last) entry.record.residual
  emitAuxs target order entry.record.aux

def emit (source : Buffer) (order : ByteOrder) : List PreparedNeed → Except String Buffer
  | [] => .ok source
  | head::tail => do
      let target ← emitOne source order head tail.isEmpty
      emit target order tail


theorem emit_auxs_eq (source : Buffer) (order : ByteOrder) (entries : List AuxRecord) :
    emitAuxs source order entries = .ok (Schema.emitRows order Reader.auxSchema source
      ((auxRows (entries.map AuxRecord.plan)).map auxValues)) := by
  induction entries generalizing source with
  | nil => rfl
  | cons head tail ih =>
    rw [emitAuxs,RowDecl.emit,instantiate_aux]
    dsimp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [ih]
    have empty : (tail.map AuxRecord.plan).isEmpty = tail.isEmpty := by cases tail <;> rfl
    simp only [List.map_cons,auxRows,Schema.emitRows,empty]
    rfl

theorem emit_one_eq (source : Buffer) (order : ByteOrder) (entry : PreparedNeed) (last : Bool) :
    emitOne source order entry last = .ok (emitBlock source order entry.plan last) := by
  rw [emitOne,RowDecl.emit,instantiate_need]
  dsimp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [emit_auxs_eq]
  rfl

theorem emit_eq (source : Buffer) (order : ByteOrder) (entries : List PreparedNeed) :
    emit source order entries = .ok (emitTable source order (entries.map PreparedNeed.plan)) := by
  induction entries generalizing source with
  | nil => rfl
  | cons head tail ih =>
    rw [emit,emit_one_eq]
    dsimp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [ih]
    have empty : (tail.map PreparedNeed.plan).isEmpty = tail.isEmpty := by cases tail <;> rfl
    simp only [List.map_cons,emitTable,empty]

theorem plan_meaning (entry : PreparedNeed) : entry.plan.meaning = entry.record.meaning := by
  simp only [PreparedNeed.plan,NeedPlan.meaning,NeedRecord.meaning,List.map_map]
  rfl


/-- Complete full-record interpretation, independent of surplus arena budget. -/
theorem emitted_decode_exact (source : Buffer) (order : ByteOrder) (pool : Window)
    (entries : List PreparedNeed) (nonempty : entries ≠ [])
    (room : tableBytes (entries.map PreparedNeed.plan) ≤ remaining)
    (numeric : source.size+remaining ≤ 2^64)
    (names : NamesAt source pool.offset pool.size (entries.map PreparedNeed.plan)) :
    decode (emitTable source order (entries.map PreparedNeed.plan)) order pool
      ⟨source.size,remaining⟩ entries.length =
        .ok ((needBlocks source.size (entries.map PreparedNeed.plan)).map Prod.fst) := by
  let plans := entries.map PreparedNeed.plan
  have mapped : plans ≠ [] := by simpa [plans] using nonempty
  have targetNames : NamesAt (emitTable source order plans) pool.offset pool.size plans := by
    intro plan member
    obtain ⟨filename,auxNames⟩ := names plan member
    have preserve (index : Nat) (text : Text)
        (observed : readText source pool.offset pool.size index = .ok text) :
        readText (emitTable source order plans) pool.offset pool.size index = .ok text := by
      have original := readText_observed observed
      exact readText_complete _ _ _ _ _
        ((congrArg Outcome.value (replay_table (cstringAt pool.offset pool.size index)
          source order plans _ original)).trans original)
    exact ⟨preserve _ _ filename,fun aux member => preserve _ _ (auxNames aux member)⟩
  have read := readNeeds_canonical plans mapped room numeric (emitted_rows source order plans) targetNames
  unfold decode
  rw [read]
  simp only [Bind.bind,Except.bind,List.length_map,needBlocks_length,plans,List.length_map,needBlocks_counts]
  have positive := List.length_pos_iff.mpr nonempty
  simp [positive,require]
  rfl

/-- Same public logical signature; no supplied target-success premise. -/
theorem emit_decode (source : Buffer) (order : ByteOrder) (pool : Window)
    (entries : List PreparedNeed) (nonempty : entries ≠ [])
    (room : tableBytes (entries.map PreparedNeed.plan) ≤ remaining)
    (numeric : source.size+remaining ≤ 2^64)
    (names : NamesAt source pool.offset pool.size (entries.map PreparedNeed.plan)) :
    ∃ target actual, emit source order entries = .ok target ∧
      decode target order pool ⟨source.size,remaining⟩ entries.length = .ok actual ∧
      actual.map NeedRecord.meaning = entries.map (fun entry => entry.record.meaning) := by
  refine ⟨_,_,emit_eq source order entries,
    emitted_decode_exact source order pool entries nonempty room numeric names,?_⟩
  rw [needBlocks_meaning]
  simp only [List.map_map,Function.comp_def,plan_meaning]

/-- Both actual windows compute the SAME full records, so agreement is reflexive. -/
theorem emit_decodeBoth (source : Buffer) (order : ByteOrder) (pool : Window)
    (entries : List PreparedNeed) (nonempty : entries ≠ [])
    (runtimeRoom : tableBytes (entries.map PreparedNeed.plan) ≤ runtimeRemaining)
    (runtimeNumeric : source.size+runtimeRemaining ≤ 2^64)
    (sectionRoom : tableBytes (entries.map PreparedNeed.plan) ≤ sectionRemaining)
    (sectionNumeric : source.size+sectionRemaining ≤ 2^64)
    (names : NamesAt source pool.offset pool.size (entries.map PreparedNeed.plan)) :
    ∃ target actual, emit source order entries = .ok target ∧
      decodeBoth target order pool ⟨source.size,runtimeRemaining⟩ pool ⟨source.size,sectionRemaining⟩
        entries.length = .ok actual ∧
      actual.map NeedRecord.meaning = entries.map (fun entry => entry.record.meaning) := by
  refine ⟨_,(needBlocks source.size (entries.map PreparedNeed.plan)).map Prod.fst,emit_eq source order entries,?_,?_⟩
  · unfold decodeBoth decodeViews
    rw [emitted_decode_exact source order pool entries nonempty runtimeRoom runtimeNumeric names]
    simp only [Bind.bind,Except.bind]
    rw [emitted_decode_exact source order pool entries nonempty sectionRoom sectionNumeric names]
    simp only [beq_self_eq_true,require,ite_true,Pure.pure,Except.pure,Functor.map,Except.map]
  · rw [needBlocks_meaning]
    simp only [List.map_map,Function.comp_def,plan_meaning]

end ElfDenotation.SharedFormat.Versions
