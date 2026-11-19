import OrdinaryInput
import Assembly
import OwnersWitness
import StagedQualification

namespace Patchelf.Research.SourceStage.MaterialAdmission
open Elf ClassView ProductionInsertion ClassWrites

private def proofOf (msg : String) {P : Prop} [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg

deriving instance DecidableEq for Format, Span, Segment, ClassView.Section, View, Except
private instance {a b} : Decidable (Apart a b) := by unfold Apart; infer_instance
private instance {schema base size field val} : Decidable (Fits schema base size field val) := by
  unfold Fits; infer_instance

private def rowProof (v : View) (src : ByteArray) (p : PathPlacement) (old : Array (Nat × Nat)) :
    Except String (PLift (RowSource v src p old)) := do
  return ⟨⟨(←proofOf "old row count").down,(←proofOf "nonzero tag").down,(←proofOf "DT_STRTAB ordinal").down,
    (←proofOf "DT_STRSZ ordinal").down,(←proofOf "distinct selectors").down,(←proofOf "dynamic file bounds").down,
    (←proofOf "dynamic record stride").down,(←proofOf "spare dynamic slot").down,(←proofOf "active rows").down,
    (←proofOf "next terminator").down,(←proofOf "row/header separation").down⟩⟩

private def mapping (r : Nat → Slot → Nat) (n size addr : Nat) (span : Span) (i : Fin n) :
    Except String (PLift (SoleMapping r n size addr span i)) := do
  return ⟨⟨(←proofOf "empty mapping").down,(←proofOf "file extent").down,(←proofOf "owner type").down,
    (←proofOf "mapping start").down,(←proofOf "mapping end").down,(←proofOf "mapping origin").down,
    (←proofOf "other LOAD coverage").down⟩⟩

structure Packet (src : ByteArray) (s : String) (a : Input) where
  ns : ClassView.Section
  old : Array (Nat × Nat)
  di : Fin a.v.segments.size
  po : Fin a.v.segments.size
  dynOwner : Fin a.v.segments.size
  materials : Materials a.v src (a.placement src s.toUTF8 29) a.pool a.dyn ns s false old a.refs di po dynOwner

def qualify (src : ByteArray) (s : String) (a : Input) : Except String (Packet src s a) := do
  let v := a.v
  let p := a.placement src s.toUTF8 29
  let some ns := v.sections[v.names]? | throw "section name owner"
  let old ← v.format.rows src a.dyn.file
  if hd : a.di < v.segments.size then
    if hp : a.load < v.segments.size then
      let di : Fin v.segments.size := ⟨a.di,hd⟩
      let po : Fin v.segments.size := ⟨a.load,hp⟩
      let row := loadFields v src p
      let some dynOwner := (List.finRange v.segments.size).find? (fun (i : Fin v.segments.size) =>
        row i .kind == 1 && row i .address ≤ a.dyn.addr &&
          a.dyn.addr+a.dyn.file.len ≤ row i .address+min (row i .fileSize) (row i .memorySize))
        | throw "missing DYNAMIC LOAD owner"
      let seen : PLift (view src = .ok v) ← proofOf "source view"
      let ⟨geometry,placement⟩ := (←Qualification.onSource v src p a.pool seen.down).down
      let free ← admit v src p.ds
      let m : PLift (Materials v src p a.pool a.dyn ns s false old a.refs di po dynOwner) :=
        ⟨⟨free.down,(←proofOf "field ranges").down,geometry,placement,seen.down,
          (←proofOf "original section bounds").down,(←proofOf "names owner").down,(←proofOf "names fixed").down,
          (←proofOf "dynamic fixed").down,(←proofOf "names in file").down,(←proofOf "names written").down,
          (←proofOf "dynamic section").down,(←proofOf "string section").down,(←proofOf "pool link").down,
          (←proofOf "dynamic section type").down,(←proofOf "pool section type").down,(←proofOf "source strings").down,
          (←proofOf "NUL in request").down,rfl,(←proofOf "old pool size").down,rfl,rfl,
          (←rowProof v src p old).down,(←proofOf "unique DT_STRTAB").down,(←proofOf "unique DT_STRSZ").down,
          (←proofOf "copy extent").down,(←proofOf "copy over header").down,(←proofOf "copy over PHT").down,
          (←proofOf "copy over source PHT").down,(←proofOf "copy over SHT").down,(←proofOf "names and copy").down,
          (←proofOf "dynamic and copy").down,(←proofOf "PHT and field writes").down,(←proofOf "DYNAMIC id").down,
          (←proofOf "DYNAMIC ≠ LOAD").down,(←proofOf "DYNAMIC file origin").down,(←proofOf "DYNAMIC VA").down,
          (←proofOf "DYNAMIC extent").down,(←mapping row _ src.size p.addr ⟨p.off,p.poolSize⟩ po).down,
          (←mapping row _ src.size a.dyn.addr a.dyn.file dynOwner).down⟩⟩
      return ⟨ns,old,di,po,dynOwner,m.down⟩
  throw "missing program index"


/-- Source packet directly yields realization and both fresh observations of the requested path. -/
theorem Packet.realizes (w : Packet src text a) :
    let p := a.placement src text.toUTF8 29
    let payload := a.pool.file.bytes src ++ text.toUTF8.push 0
    ∃ mid, originalStage a.v src p a.pool payload = .ok mid ∧
      let out := copyPool payload mid p.off
      let expected := a.refs.push (29,text.toUTF8)
      view out = .ok (stagedView a.v src p) ∧
        (stagedView a.v src p).dynamicStrings out = .ok expected ∧
        runtimeStrings (stagedView a.v src p) out = .ok expected :=
  assembled _ _ _ _ _ _ _ false _ _ _ _ _ w.materials

def readMaterials (src : ByteArray) (s : String) : Except String ((a : Input) × Packet src s a) := do
  let a ← readOrdinary src
  return ⟨a, ← qualify src s a⟩


end Patchelf.Research.SourceStage.MaterialAdmission
