import MipsSymbolPlan
import ModeColumns
import TagCoordinates
import ModeVirtualFrame
open Patchelf Elf ClassView StoredNeeded Fields Fields.VersionGrowth ModeSource
set_option smartUnfolding false
namespace ModeVersions

private theorem value (rs : Array (Nat×Nat)) (mode : tag=15 ∨ tag=29) (other : pathTag k=false) (a b : String) :
    dynamicValue (rs.map (tagOnly tag)) k a b=dynamicValue rs k a b := by
  unfold dynamicValue; rw [selected rs mode other]
private theorem coord (rs : Array (Nat×Nat)) (mode : tag=15 ∨ tag=29) (other : pathTag k=false) :
    DirectRelocations.coord (rs.map (tagOnly tag)) k=DirectRelocations.coord rs k := by
  unfold DirectRelocations.coord; rw [selected rs mode other]

theorem symbol_tag (v : View) (size : Nat) (read : Read) (origin : Nat → Nat → Except String Span)
    (layers : List LoadPages) (entry : Nat → Nat) (addr : Nat) (rows : Array (Nat×Nat)) (pool : ByteArray)
    (mode : tag=15 ∨ tag=29) :
    readSymbols v size read origin layers entry addr (rows.map (tagOnly tag)) pool =
      readSymbols v size read origin layers entry addr rows pool := by
  simp (disch := decide) only [readSymbols,relCounts,DirectRelocations.required,coord rows mode,
    value rows mode,selectedIndex rows mode]

def symbolPair (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s)
    (r : ModeVirtual.Role s layers root) (mode : tag=15 ∨ tag=29) :
    Except String {sym // MappedVersym.observeRows s.v src layers r.addr r.oldRows (r.pool.bytes src)=.ok sym ∧
      MappedVersym.observeRows s.v (emit src s.ws) layers r.addr r.rows (r.pool.bytes src)=.ok sym} := do
  if scope : SysvVersioned r.oldRows then
    have fresh : SysvVersioned r.rows := by
      rw [r.shape]
      simpa (disch := decide) only [SysvVersioned,RelRows,any_tag _ mode,selected _ mode] using scope
    let oldOrigin := s.v.runtimeOrigin (some layers) src
    let oldEntry := fun i => s.v.format.field src s.v.format.sectionTable (s.v.shBase i) .entrySize
    let read := fun a n => (ModeObjects.protectedRead s.v src s.ws layers a n).map Subtype.val
    have transport (a n : Nat) : Preserves (read a n) (s.v.runtimeBytes (some layers) src a n) ∧
        Preserves (read a n) (s.v.runtimeBytes (some layers) (emit src s.ws) a n) := by
      dsimp only [read]
      cases ModeObjects.protectedRead s.v src s.ws layers a n with
      | error e => constructor <;> intro _ h <;> cases h
      | ok cell => exact ⟨fun _ h => Except.ok.inj h ▸ cell.property.1,fun _ h => Except.ok.inj h ▸ cell.property.2⟩
    match h : readSymbols s.v src.size read oldOrigin layers oldEntry r.addr r.oldRows (r.pool.bytes src) with
    | .error e => throw e
    | .ok val =>
      return ⟨val,by
        rw [reader_eq _ _ _ _ _ _ scope]
        exact readForward _ _ _ _ _ _ _ _ _ _ _ (fun a n => (transport a n).1) (fun _ _ => rfl) _ h,
        by
        rw [reader_eq _ _ _ _ _ _ fresh,r.shape,symbol_tag _ _ _ _ _ _ _ _ _ mode,emit_size]
        have orig : s.v.runtimeOrigin (some layers) (emit src s.ws)=oldOrigin := by
          funext a n
          simp only [oldOrigin,View.runtimeOrigin,emit_size]
          split <;> rfl
        rw [orig]
        exact readForward _ _ _ _ _ _ _ _ _ _ _ (fun a n => (transport a n).2)
          (fun i hi => (congrFun (cap.headerSource.sectionFields s.seen i hi) .entrySize).symm) _ h⟩
  throw "source version reader requires SysV hash, VERSYM and at most main REL"
end ModeVersions
