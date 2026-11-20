import ObserveOccupied
import CertifiedWitness
import ProgramExtent

namespace Patchelf.Research.OccupiedPath
open Elf ClassView ProductionInsertion SourceStage RelocationReads

/-- The normalized constructor's actual output retains the alignment-tagged sample,
    with no check on the output needed to establish success. -/
theorem emitted_sample {canonical raw : ByteArray} (j : JointOrdinary.Admission canonical raw) :
    sample (JointOrdinary.emit j).val = sample canonical := by
  let m := j.material
  have machine : sourceHeader canonical .machine ≠ 8 := by
    simpa only [m.materials.geometry.format,sourceHeader] using j.machine
  obtain ⟨mid,stage,written,_,_,_⟩ := original_insert j.a canonical raw m.ns m.old m.di m.po m.dynOwner
    4096 j.operation m.materials machine j.loadType j.retained
  rw [Except.ok.inj ((JointOrdinary.emit j).property.1.symm.trans written)]
  exact m.materials.observe_relocations alignedTable stage j.beforeRows j.beforeDynamic j.roleRoom

private def check {P : Prop} [Decidable P] (reason : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error reason

/-- Apply the existing writer to a form derived entirely from original metadata.
    Original references and original relocation records must agree on that form. -/
structure AvailableAt (src raw : ByteArray) (watch : Option (Fin 8)) where
  canonical : ByteArray
  prepared : choose src watch = .ok canonical
  byte : Option Nat
  originalByte : observeByte src watch = .ok byte
  observed : observeByte canonical watch = .ok byte
  packet : JointOrdinary.Admission canonical raw
  original : strings src = .ok (packet.a.refs,packet.a.refs)
  originalParsed : (parse src).isOk = true
  sourcePublish : PublicationSource src
  table : Sample
  read : sample src = .ok table
  unchanged : sample canonical = .ok table

def availableAt (src raw : ByteArray) (watch : Option (Fin 8)) : Except String (AvailableAt src raw watch) := do
  match e : choose src watch with
  | .error why => throw why
  | .ok canonical =>
    let byte ← observeByte src watch
    let originalByte ← check (P := observeByte src watch = .ok byte) "source elected byte missing"
    let observed ← check (P := observeByte canonical watch = .ok byte) "elected byte changes"
    let packet ← JointOrdinary.read canonical raw
    let old ← check (P := strings src = .ok (packet.a.refs,packet.a.refs)) "occupied DYNAMIC strings differ"
    let parsed ← check (P := (parse src).isOk = true) "invalid source ELF"
    let publish ← check (P := PublicationSource src) "original source cache or format"
    match r : sample src with
    | .error why => throw why
    | .ok table =>
      let eq ← check (P := sample canonical = .ok table) "DYNAMIC size fields alias a relocation observation"
      return ⟨canonical,e,byte,originalByte.down,observed.down,packet,old.down,parsed.down,publish.down,table,r,eq.down⟩

abbrev available (src raw : ByteArray) := availableAt src raw none

structure EffectAt (src raw out : ByteArray) (refs : Refs) (watch : Option (Fin 8)) : Prop where
  elected : ∃ b, observeByte src watch = .ok b ∧ observeByte out watch = .ok b
  parsed : (parse src).isOk = true
  valid : validateBytes out = .ok ()
  old : strings src = .ok (refs,refs)
  new : strings out = .ok (refs.push (29,raw),refs.push (29,raw))
  retained : ∃ values, sample src = .ok values ∧ sample out = .ok values
  accepted : retainRuntimeRelocations src out = .ok ()

theorem usefulAt (h : AvailableAt src raw watch) :
    ∃ out, realizeAt src raw watch = .ok out ∧ EffectAt src raw out h.packet.a.refs watch := by
  let out := (JointOrdinary.emit h.packet).val
  have run := (JointOrdinary.emit h.packet).property
  have same : sample out = sample src := (emitted_sample h.packet).trans (h.unchanged.trans h.read.symm)
  have watched : observeByte out watch = observeByte h.canonical watch := by
    cases watch with
    | none => rfl
    | some lane =>
      have field : programExtent out = programExtent h.canonical := JointOrdinary.emit_extent h.packet
      simp only [observeByte,field]
  refine ⟨out,?_,⟨h.byte,h.originalByte,watched.trans h.observed⟩,h.originalParsed,run.2.1.valid,h.original,strings_of_dense run.2.1.new,
    ⟨h.table,h.read,same.trans h.read⟩,checked _ _ _ h.read same⟩
  simp only [realizeAt,h.prepared,h.original,h.read,run.1,
    h.originalParsed,run.2.1.valid,strings_of_dense run.2.1.new,
    show sample (JointOrdinary.emit h.packet).val = .ok h.table from same.trans h.read,
    show observeByte (JointOrdinary.emit h.packet).val watch = .ok h.byte from watched.trans h.observed,
    h.originalByte,decide_true,beq_self_eq_true, Bool.true_and,
    bind,Except.bind,need,if_true,pure,Except.pure]
  rfl

/-- For a reached source read, the command reaches the actual destination write with the
    computed bytes. An IO error from that write remains observable. -/
theorem publishAt (h : AvailableAt src raw watch) (input dest : System.FilePath) (first afterRead : Void IO.RealWorld)
    (opened : IO.FS.readBinFile input first = .ok src afterRead) :
    ∃ out, EffectAt src raw out h.packet.a.refs watch ∧ writeAt input dest raw watch first = IO.FS.writeBinFile dest out afterRead := by
  obtain ⟨out,run,meaning⟩ := usefulAt h
  refine ⟨out,meaning,?_⟩
  unfold writeAt
  change EST.bind _ _ first = _
  simp [EST.bind,opened,run,IO.ofExcept]
  rfl

abbrev Effect (src raw out : ByteArray) (refs : Refs) := EffectAt src raw out refs none

theorem useful (h : AvailableAt src raw none) : ∃ out, realize src raw = .ok out ∧ Effect src raw out h.packet.a.refs :=
  usefulAt h

end Patchelf.Research.OccupiedPath
