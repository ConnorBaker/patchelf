import RepairFootprint
import EarlierStored
import ProjectFile
import NoteFrameCapture

namespace VersionWord.Joint
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement Patchelf.Elf.MappedRequirements
open Patchelf.Elf.ClassView.NeededRoleRows

private def two (rs : List Role) : Except String {x : Role × Role // rs = [x.1,x.2]} :=
  match rs with | [a,b] => .ok ⟨(a,b),rfl⟩ | _ => .error "expected two loader roles"

private theorem compose (src : ByteArray) (base more : Words) : emit (emit src base) more = emit src (more++base) := by
  simp [emit,List.foldr_append]

structure Possible (src : ByteArray) (pairs : List Names) (source : Source) where
  base : Words
  extra : Words
  stored : foreignStored src pairs = .ok (emit src base)
  repaired : MappedRequirements.repair src (emit src base) source pairs = .ok (emit src (extra++base))

def possible (src : ByteArray) (pairs : List Names) (o : Owner src) : Except String (Possible src pairs o.source) := do
  let ⟨base,standard⟩ ← storedPlan src pairs
  let f ← projectFile src base pairs o
  let ⟨(x,y),initialRoles⟩ ← two f.target.roles
  have initial := twoReads f.elected initialRoles
  let ⟨more,predict⟩ ← record (proposed f.target.view (o.source.roles.map (·.requirements)) [x.requirements,y.requirements] pairs)
  let combined := more ++ base
  let g ← projectFile src combined pairs o
  let ⟨(z,t),endRoles⟩ ← two g.target.roles
  let ⟨(a,b),startRoles⟩ ← two o.source.roles
  have ends := twoReads g.elected endRoles
  let ⟨ns,sn,cn⟩ ← NoteSelectors.capture src combined
  let ⟨license⟩ ← needProof ((more.all fun (s,_) => MappedVersym.pointerAllowed f.target.view [x.origin,y.origin] s) = true ∧
    (some g.target.objectData == some o.source.objectData) = true ∧
    (MappedDefinitions.meaning (o.source.roles.map (·.definitions)) == MappedDefinitions.meaning [z.definitions,t.definitions]) = true ∧
    symbolStable a.symbols.table? z.symbols.table? = true ∧ symbolStable b.symbols.table? t.symbols.table? = true)
    "direct provider writes or stable version resources unavailable"
  have defs := definitions_same ends license.2.2.1
  have ver := versions_same ends (source := o.source) (by simp only [startRoles,List.map_cons,List.map_nil]) license.2.2.2.1 license.2.2.2.2
  have ends' : TwoReads (emit (emit src base) more) g.target z t := compose src base more ▸ ends
  return ⟨base,more,standard,by
    rw [← compose] at cn defs ver ⊢
    exact direct_output initial ends' predict license.1 license.2.1 sn cn defs ver⟩
end VersionWord.Joint
