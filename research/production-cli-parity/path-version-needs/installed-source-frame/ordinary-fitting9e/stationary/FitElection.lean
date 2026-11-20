import FittingNames
import SelectedSections
import SelectedRole
import CountsForRows
import PathScalarRecords
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname PathPublication RuntimePathStop NameWalk
namespace VersionSupport.Fitting
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private instance (p : ByteArray) (r : Nat × Nat) : Decidable (PlanName.Well p r) := by
  unfold PlanName.Well; infer_instance

def sourceRole (text : ByteArray) (force : Bool) :
    RoleJudge (RoleOutcome.left text force) RoleOutcome.right := fun _ old new rs next u t hu ht => do
  let atRow := rs.findIdx fun row => pathTag row.1
  let some (tag,i) := rs[atRow]? | throw "missing existing path cell"
  let pre := rs.toList.take atRow
  let post := rs.toList.drop (atRow+1)
  let ⟨shape⟩ ← demand (rs = PlanName.rows pre post tag i ∧ next = rs) "changed path coordinates"
  let ⟨mode⟩ ← demand ((if force then 15 else 29) = tag) "different source path mode"
  let ⟨nonempty⟩ ← demand (text.isEmpty = false) "requires a nonempty request"
  let ⟨lookup⟩ ← demand ((StringTable.mk new).lookup i = some text) "source slot does not hold the proposed path"
  let ⟨keep⟩ ← demand (∀ r ∈ pre ++ post, PlanName.Well old r ∧ PlanName.Well new r ∧ pathTag r.1 = false) "unsupported retained row"
  let ⟨names⟩ ← demand (∀ r ∈ pre ++ post, pathStringTag r.1 = true →
    (StringTable.mk old).lookup r.2 = (StringTable.mk new).lookup r.2) "changed retained dynamic reference"
  return ⟨by
    rw [shape.2,shape.1] at ht ⊢
    rw [shape.1] at hu
    exact PlanName.fittingRole force text nonempty mode lookup keep names hu ht⟩

def paths (src text : ByteArray) (force : Bool) (ws : Words) :
    Except String {s : PathNameSource // pathNameSource src = .ok (some s) ∧
      ∃ t, pathNameSource (emit src ws) = .ok (some t) ∧
        t.view = s.view ∧ normalize t.meaning = setMeaning s.meaning text force ∧
        policies t = policies s ∧ retainRuntimeRelocations src (emit src ws) = .ok ()} := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨some s,input⟩ ← marked (pathNameSource src) | throw "missing registered source"
  let some r := s.worlds.head? >>= (·.2.head?) | throw "missing elected role"
  let n := r.rows.size
  let ⟨rel⟩ ← qualifyObserved v src ws hv (some n)
  let fixed ← fixedPair v src ws hv rel.2.2
  let L := RoleOutcome.left text force
  let R := RoleOutcome.right
  let ⟨sections⟩ ← qualifySectionsText L R n v src ws (sourceRole text force)
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairWithPool (fun _ _ => ()) L R n v src ws (countsForRows v src ws) w.2.1 o (sourceRole text force)) w.2.2) fixed.worlds
  return ⟨s,input,by
    obtain ⟨_,_,before,after,s',t,rfl,rfl,va,vt,syms,links,worlds⟩ :=
      RoleWalk.reads_with_pool (fun _ _ => ()) L R fixed.source fixed.output sections.toSectionsKeep sections.text roles
    obtain rfl := Option.some.inj (Except.ok.inj (before.symm.trans input))
    have l := congrArg (Array.map Prod.snd) links
    let proj := List.map fun (wr : Nat × List (List LoadPages × DeclaredSymbolNames × (Unit × Array (Nat × Nat × Nat)) × PathStrings × RoleOutcome.Rows)) =>
      (wr.1,wr.2.map fun r => (r.2.1,r.2.2.2))
    have w := congrArg proj worlds
    simp only [RoleWalk.extentLinks,Array.map_map,Function.comp_def] at l
    simp only [proj,RoleWalk.poolWorlds,RoleWalk.poolRoles,List.map_map,Function.comp_def] at w
    obtain ⟨path,policy⟩ := RoleOutcome.effects syms l w
    exact ⟨t,after,vt.trans va.symm,path,policy,rel.1⟩⟩
end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.paths
