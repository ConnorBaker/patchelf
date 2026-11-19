import FinalClass
import JointOrdinarySource
import TypedSuccess
import PerRunOutput
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView SourceStage ProductionRemoval

/-- Read both selected views of DYNAMIC string references starting from the
file's own header. The section selector and runtime address mapping are independent. -/
def stringViews (bytes : ByteArray) : Except String (Array (Nat × ByteArray) × Array (Nat × ByteArray)) := do
  let v ← view bytes
  return (← v.dynamicStrings bytes, ← runtimeStrings v bytes)

private theorem read_views (bytes : ByteArray) (v : View) (refs : Array (Nat × ByteArray))
    (header : view bytes = .ok v) (sections : v.dynamicStrings bytes = .ok refs)
    (program : runtimeStrings v bytes = .ok refs) : stringViews bytes = .ok (refs,refs) := by
  simp only [stringViews,header,bind,Except.bind,sections,program]
  rfl

/-- Source-only public success for native nonempty RUNPATH insertion in the
selected zero-advance family. Produces bytes, their actual meaning, finite
validation and the effect of the real literal CLI on a reached input read. -/
theorem native_public {src : ByteArray} {s : String} (j : JointOrdinary.Admission src s) :
    ∃ out, setClassPath src s.toUTF8 false none 4096 false = .ok out ∧
      validateBytes out = .ok () ∧
      stringViews src = .ok (j.a.refs,j.a.refs) ∧
      let refs := j.a.refs.push (29,s.toUTF8)
      stringViews out = .ok (refs,refs) ∧
      ∀ (dest : String) (initial : Void IO.RealWorld),
        s.startsWith "@" = false → dest.startsWith "@" = false → dest ≠ "" →
        ReachedSource src initial →
        CLI.runFlags ["--set-rpath",s,"--output",dest,"input.elf"] initial = literalCommand dest out initial := by
  let a := j.a
  let m := j.material
  let i := j.typed
  have machine : sourceHeader src .machine ≠ 8 := by
    simpa only [m.materials.geometry.format,sourceHeader] using j.machine
  obtain ⟨mid,stage,written,viewOut,sectionStrings,runtime⟩ := original_insert
    a src s m.ns m.old m.di m.po m.dynOwner 4096 j.operation m.materials machine j.loadType j.retained
  let out := copyPool (a.payload src s.toUTF8) mid (a.placement src s.toUTF8 29).off
  have stageTyped : i.before = .ok mid := by
    change originalStage i.v src i.p i.pool i.payload = _
    rw [i.view,i.placement,i.sourcePool,show i.payload = _ from i.sourcePayload.symm]
    exact stage
  have valid := (i.dynamic_of_gates m j.operation).valid_after stageTyped
  change validateBytes (copyPool i.payload mid i.p.off) = .ok () at valid
  rw [show i.payload = _ from i.sourcePayload.symm,i.placement] at valid
  have parsed : (parse src).isOk = true := by
    rw [parsed_source src i.h i.tables.header i.resources.loadable.toIsValid]; rfl
  refine ⟨out,written,valid,?_,?_,?_⟩
  · exact read_views src j.a.v j.a.refs j.operation.parsed j.operation.strings j.operation.runtime
  · exact read_views out _ _ viewOut sectionStrings runtime
  · intro dest initial literal literalDest named reached
    exact literal_publication_at s dest src out initial literal literalDest named reached parsed valid written

end Patchelf.Research.ProductionInsertion
