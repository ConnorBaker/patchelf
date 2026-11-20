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

abbrev Capture := (PathStrings × RoleOutcome.Rows) × NameWalk.Rs

def attach (action : NameWalk.Rs → PathStrings → PathStrings × RoleOutcome.Rows)
    (rows : NameWalk.Rs) (refs : PathStrings) : Capture := (action rows refs,rows)

def keyed (pool : ByteArray → ByteArray) (r : PathNameRole) :=
  (r.extent,r.layers,r.symbols,r.uses,r.rows,pool r.pool)

def keys (pool : ByteArray → ByteArray) (s : PathNameSource) :=
  s.worlds.map fun w => (w.1,w.2.map (keyed pool))

def withRows (text : ByteArray) (force : Bool) :
    RoleJudge (attach (RoleOutcome.left text force)) (attach RoleOutcome.right) :=
  fun field a b rs next u t hu ht => do
    let ⟨eq⟩ ← demand (next = rs) "requires stable DYNAMIC rows"
    let ⟨effect⟩ ← sourceRole text force field a b rs next u t hu ht
    return ⟨Prod.ext effect eq.symm⟩

def election (src text : ByteArray) (force : Bool) (ws : Words) (rewrite : ByteArray → ByteArray) :
    Except String {s : PathNameSource // pathNameSource src = .ok (some s) ∧
      ∃ t, pathNameSource (emit src ws) = .ok (some t) ∧
        t.view = s.view ∧ normalize t.meaning = setMeaning s.meaning text force ∧
        policies t = policies s ∧ retainRuntimeRelocations src (emit src ws) = .ok () ∧
        t.linked.map (·.extent) = s.linked.map (·.extent) ∧ keys id t = keys rewrite s} := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨some s,input⟩ ← marked (pathNameSource src) | throw "missing registered source"
  let some r := s.worlds.head? >>= (·.2.head?) | throw "missing elected role"
  let n := r.rows.size
  let ⟨rel⟩ ← qualifyObserved v src ws hv (some n)
  let fixed ← fixedPair v src ws hv rel.2.2
  let L := attach (RoleOutcome.left text force)
  let R := attach RoleOutcome.right
  let A := fun (e : Span) (p : ByteArray) => (e,rewrite p)
  let ⟨sections⟩ ← qualifySectionsText L R n v src ws (withRows text force)
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairWithImages A Prod.mk L R n v src ws (countsForRows v src ws) w.2.1 o (withRows text force)) w.2.2) fixed.worlds
  return ⟨s,input,by
    obtain ⟨_,_,before,after,s',t,rfl,rfl,va,vt,syms,links,worlds⟩ :=
      RoleWalk.reads_with_images A Prod.mk L R fixed.source fixed.output sections.toSectionsKeep sections.text roles
    obtain rfl := Option.some.inj (Except.ok.inj (before.symm.trans input))
    have l := congrArg (Array.map (fun x => x.2.1)) links
    have links' := congrArg (Array.map Prod.fst) links
    let project := fun {β : Type} (fn : List LoadPages × DeclaredSymbolNames × ((Span × ByteArray) × Array (Nat × Nat × Nat)) × Capture → β) =>
      List.map fun (wr : Nat × List _) => (wr.1, wr.2.map fn)
    have w := congrArg (project (fun r => (r.2.1,r.2.2.2.1))) worlds
    have key := congrArg (project (fun r => (r.2.2.1.1.1,r.1,r.2.1,r.2.2.1.2,r.2.2.2.2,r.2.2.1.1.2))) worlds
    simp only [RoleWalk.extentLinks,Array.map_map,Function.comp_def] at l links'
    simp only [project,RoleWalk.poolWorlds,RoleWalk.poolRoles,List.map_map,Function.comp_def] at w key
    obtain ⟨path,policy⟩ := RoleOutcome.effects syms l w
    exact ⟨t,after,vt.trans va.symm,path,policy,rel.1,links'.symm,key.symm⟩⟩
end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.election
