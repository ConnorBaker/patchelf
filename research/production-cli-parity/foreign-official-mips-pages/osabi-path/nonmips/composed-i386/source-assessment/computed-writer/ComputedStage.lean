import AllocationPrefix
import Owners
import WordsLaw
open Patchelf Elf ClassView StoredNeeded Patchelf.Research.ClassWrites
namespace PoolAppend
/-- The actual singleton move and two LOAD updates, before DYNAMIC writes. -/
def Source.metadataStage (o : Source src text) (buf : ByteArray) : Except String ByteArray := do
  let mut target ← writeMove o.v src buf o.move none
  for slot in [Slot.fileSize,.memorySize] do
    target ← o.v.format.put target o.v.format.program (o.v.phBase o.load) slot o.loadSize
  return target

def Source.dynamicFields (o : Source src text) (tab sizeRow stop tag : Nat) :=
  let base := fun i => o.dyn.file.pos+i*o.v.format.dynamic.size
  stringFields (base tab) (base sizeRow) (base stop)
    o.move.addr o.move.payload.size tag o.pool.file.len

/-- Exact chronological continuation through the actual allocator, metadata
    writes, DYNAMIC scalar writes, original-source symbol owners and splice. -/
def Source.writeStage (o : Source src text) (page tab sizeRow stop tag : Nat) : Except String (Nat × ByteArray) := do
  let (d,patched) ← makeRoom o.v src src o.area (max 1 page)
  let target ← o.metadataStage patched
  let target ← applyStringFields o.v.format target (o.dynamicFields tab sizeRow stop tag)
  let target ← transportOwners o.v src target #[o.move]
  return (d,installMoves target o.cut d #[o.move])

def Source.dynamicWords (o : Source src text) (tab sizeRow stop tag : Nat) :=
  schedule o.v.format 0 0 ((o.dynamicFields tab sizeRow stop tag).map (ScheduleStudy.origin o.v.format))

/-- This names the unmodified writer slice, including its singleton loop. -/
def Source.literalStage (o : Source src text) (page tab sizeRow stop tag : Nat) : Except String (Nat × ByteArray) := do
  let (d,patched) ← makeRoom o.v src src o.area (max 1 page)
  let mut target := patched
  for m in #[o.move] do
    target ← writeMove o.v src target m (if m.index == o.ds then none else none)
  for slot in [Slot.fileSize,.memorySize] do
    target ← o.v.format.put target o.v.format.program (o.v.phBase o.load) slot o.loadSize
  let base := fun i => o.dyn.file.pos+i*o.v.format.dynamic.size
  target ← o.v.format.put target o.v.format.dynamic (base tab) .value o.move.addr
  target ← o.v.format.put target o.v.format.dynamic (base sizeRow) .value o.move.payload.size
  target ← o.v.format.put target o.v.format.dynamic (base stop) .tag tag
  target ← o.v.format.put target o.v.format.dynamic (base stop) .value o.pool.file.len
  target ← transportOwners o.v src target #[o.move]
  return (d,installMoves target o.cut d #[o.move])

theorem Source.literal_stage (o : Source src text) (page tab sizeRow stop tag : Nat) :
    o.literalStage page tab sizeRow stop tag = o.writeStage page tab sizeRow stop tag := by
  simp only [Source.literalStage,Source.writeStage,Source.metadataStage,Source.dynamicFields,
    stringFields,applyStringFields,List.foldlM_cons,List.foldlM_nil,
    ←Array.forIn_toList,List.forIn_cons,List.forIn_nil,
    ite_self]
  simp [bind_assoc]

structure Stage (o : Source src text) (page tab sizeRow stop tag : Nat) where
  delta : Nat
  positive : 0 < delta
  words : Words
  realized : o.literalStage page tab sizeRow stop tag =
    .ok (delta,installMoves (emit src words) o.cut delta #[o.move])

/-- Every assignment is elected from the original file: the allocator, five
    metadata fields, four requested DYNAMIC scalars, then symbol owners. -/
def Source.computedStage (o : Source src text) (page tab sizeRow stop tag : Nat) :
    Except String (Stage o page tab sizeRow stop tag) := do
  let p ← o.prefix page
  let xs := o.dynamicFields tab sizeRow stop tag
  letI : Decidable (∀ x ∈ xs.map (ScheduleStudy.origin o.v.format),
      Fits x.schema x.base src.size x.slot x.value) := by unfold Fits; infer_instance
  if fits : ∀ x ∈ xs.map (ScheduleStudy.origin o.v.format),
      Fits x.schema x.base src.size x.slot x.value then do
    let own ← SymbolOwners.admit o.v src #[o.move]
    let ws := own.val ++ o.dynamicWords tab sizeRow stop tag ++ o.words p.d
    return ⟨p.d,p.positive,ws,by
      have moved := p.moved
      have fields := ScheduleStudy.fields_emit o.v.format (emit src (o.words p.d)) xs
        (by simpa only [emit_size] using fits)
      have owners := own.property (emit (emit src (o.words p.d)) (o.dynamicWords tab sizeRow stop tag))
        (by simp only [emit_size])
      rw [Source.literal_stage]
      unfold Source.writeStage
      rw [p.room]
      change (do
        let target ← o.metadataStage (emit src (roomWords o.v src o.area.pos p.d))
        let target ← applyStringFields o.v.format target xs
        let target ← transportOwners o.v src target #[o.move]
        pure (p.d,installMoves target o.cut p.d #[o.move])) = _
      change (do
        let target ← (do
          let mut out ← writeMove o.v src (emit src (roomWords o.v src o.area.pos p.d)) o.move none
          for k in [Slot.fileSize,.memorySize] do
            out ← o.v.format.put out o.v.format.program (o.v.phBase o.load) k o.loadSize
          pure out : Except String ByteArray)
        let target ← applyStringFields o.v.format target xs
        let target ← transportOwners o.v src target #[o.move]
        pure (p.d,installMoves target o.cut p.d #[o.move])) = _
      rw [moved]
      simp only [bind,Except.bind]
      rw [fields]
      change (do
        let target ← transportOwners o.v src (emit (emit src (o.words p.d)) (o.dynamicWords tab sizeRow stop tag)) #[o.move]
        pure (p.d,installMoves target o.cut p.d #[o.move])) = _
      rw [owners]
      simp only [bind,Except.bind,pure,Except.pure]
      simp only [ws,emit_append,List.append_assoc]⟩
  else throw "DYNAMIC scalar assignment exceeds original source bounds"
end PoolAppend
#print axioms PoolAppend.Source.computedStage
