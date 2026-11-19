import MaterialAdmission
import DynamicWitness
import RetainedSegments

namespace Patchelf.Research.SourceStage.JointOrdinary
open Elf ClassView ProductionInsertion MaterialAdmission

private def verify (label : String) {P : Prop} [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error label

def gates (src : ByteArray) (s : String) (a : Input) (m : Packet src s a) :
    Except String (PLift (Gates a src s.toUTF8 29 4096)) := do
  let g := m.materials
  return ⟨⟨g.seen,g.dynamic,g.str,(←verify "pool identity").down,(←verify "source strings").down,
    .inr rfl,(←verify "source already has path").down,(←verify "existing cache").down,
    (←verify "empty request").down,(←verify "source runtime strings").down,(←verify "pool linkage").down,
    (←verify "DYNAMIC identity").down,(←verify "DYNAMIC extent").down,(←verify "pool LOAD identity").down,
    (←verify "pool LOAD flags or sizes").down,(←verify "metadata before allocation").down,
    (←verify "new pool alignment").down,(←verify "ELF word capacity").down,(←verify "zero allocation room").down,
    (←verify "other loaded page ranges").down,(←verify "page crossing").down,(←verify "spare row").down,
    (←verify "DT_STRTAB").down,(←verify "DT_STRSZ").down,(←verify "source pool coordinates").down⟩⟩

structure Admission (src : ByteArray) (s : String) where
  a : Input
  material : Packet src s a
  operation : Gates a src s.toUTF8 29 4096
  typed : SelectedInput src s a 29
  retained : RetainedSegments.Resources a.v src (a.placement src s.toUTF8 29) (a.payload src s.toUTF8)
  machine : a.v.format.field src a.v.format.header 0 .machine ≠ 8
  loadType : ∀ old, a.v.segments[a.load]? = some old → old.kind = 1

def read (src : ByteArray) (s : String) : Except String (Admission src s) := do
  let a ← readOrdinary src
  let m ← qualify src s a
  let g ← gates src s a m
  let i ← typedWitness src s a 29
  let ok ← verify (P := RetainedSegments.admitted a.v src (a.placement src s.toUTF8 29) (a.payload src s.toUTF8) = true)
    "retained segment intersects writes"
  let machine ← verify (P := a.v.format.field src a.v.format.header 0 .machine ≠ 8) "MIPS"
  let some old := a.v.segments[a.load]? | throw "pool LOAD absent"
  let same ← verify (P := a.v.segments[a.load]? = some old) "pool LOAD change"
  let load ← verify (P := old.kind = 1) "pool owner is not LOAD"
  return ⟨a,m,g.down,i,RetainedSegments.admitted_sound _ _ _ _ ok.down,machine.down,fun _ hs =>
    (Option.some.inj (hs.symm.trans same.down)) ▸ load.down⟩

end Patchelf.Research.SourceStage.JointOrdinary
