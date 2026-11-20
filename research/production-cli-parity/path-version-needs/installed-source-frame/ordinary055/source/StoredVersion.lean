import PlanName
import Certify
import PathScalarRecords
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded
namespace VersionSupport
set_option maxHeartbeats 500000
attribute [local irreducible] MappedPathSet.prepare planPathIndices retainRuntimeRelocations pathNameSource

structure Choices (text : ByteArray) where
  entries : List (PathIndex × Nat)
  exactName : ∀ site i, (site,i) ∈ entries → site.counted = none → site.pool.lookup i = some text

/-- Original path-index/vacancy resources, relocation support and version-demand
support witness successful construction by the real stored placement. -/
def pickedVersion (src text : ByteArray) (force : Bool) :
    Except String {record : PathNameSource × Words × PathVersionNeeds.Meaning × Choices text //
      pathNameSource src = .ok (some record.1) ∧ src ≠ emit src record.2.1 ∧
      MappedPathSet.stored src record.1 (if force then 15 else 29) text = .ok (emit src record.2.1) ∧
      retainRuntimeRelocations src (emit src record.2.1) = .ok () ∧
      SourceFrame src record.2.1 record.1 ∧ view (emit src record.2.1) = view src ∧
      PathVersionNeeds.atSource src record.1 = .ok record.2.2.1 ∧
      projected (emit src record.2.1) record.1.view (keys record.1) = .ok record.2.2.1} := do
  let ⟨s,read⟩ ← marked (pathNameSource src)
  let ⟨s,active⟩ ← StoredNeeded.stored s
  let tag := if force then 15 else 29
  let ⟨p,prep⟩ ← marked (MappedPathSet.prepare src s tag true (text.isEmpty && !false))
  let ⟨first,site⟩ ← StoredNeeded.stored (p.sites[0]?)
  let ⟨which,chosen⟩ ← marked (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads)
  let ⟨(picked,ws),actual⟩ ← StoredNeeded.stored which
  let some changed := ws.attach.find? (fun e => e.val.1.bytes src != e.val.2) | throw "no changed scalar"
  let hcode ← Patchelf.Research.Soname.demand (Licensed src ws []) "unlicensed scalar"
  let hd ← Patchelf.Research.Soname.demand (changed.val.1.bytes src ≠ changed.val.2) "no differing byte"
  have different : src ≠ emit src ws := fun same => hd.down ((congrArg changed.val.1.bytes same).trans (emit_word hcode.down (by simpa using changed.property)))
  let ⟨v,hv⟩ ← marked (view src)
  let some r := s.worlds.head? >>= (·.2.head?) | throw "missing elected role for count"
  let ⟨rel⟩ ← Patchelf.Research.PathPublication.qualifyObserved v src ws hv (some r.rows.size)
  let ⟨frame⟩ ← qualify src ws s
  let ⟨meaning,old⟩ ← marked (PathVersionNeeds.atSource src s)
  have assignment := chosen.trans (congrArg Except.ok actual)
  let codes : Choices text := ⟨picked,fun _ _ mem plain => PlanName.plannedName assignment mem plain⟩
  return ⟨(s,ws,meaning,codes), read.trans (by rw [active]),different,by
      dsimp only [tag] at prep
      simp only [MappedPathSet.stored,prep,site,assignPathIndices,assignment,rel.1,bind,Except.bind,pure,Except.pure],
    rel.1,frame,rel.2.2.trans hv.symm,old,(source_projected frame).trans old⟩
def storedVersion (src text : ByteArray) (force : Bool) :
    Except String {record : PathNameSource × Words × PathVersionNeeds.Meaning //
      pathNameSource src = .ok (some record.1) ∧ src ≠ emit src record.2.1 ∧
      MappedPathSet.stored src record.1 (if force then 15 else 29) text = .ok (emit src record.2.1) ∧
      SourceFrame src record.2.1 record.1 ∧ view (emit src record.2.1) = view src ∧
      PathVersionNeeds.atSource src record.1 = .ok record.2.2 ∧
      projected (emit src record.2.1) record.1.view (keys record.1) = .ok record.2.2} := do
  let ⟨(s,ws,m,_),proof⟩ ← pickedVersion src text force
  return ⟨(s,ws,m),proof.1,proof.2.1,proof.2.2.1,proof.2.2.2.2⟩
end VersionSupport
#print axioms VersionSupport.storedVersion
