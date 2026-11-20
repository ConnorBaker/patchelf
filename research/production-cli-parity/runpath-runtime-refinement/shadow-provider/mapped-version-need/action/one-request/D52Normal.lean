import Patchelf.Elf.NeededSpelling
open Patchelf.Elf
namespace Patchelf.Elf.VersionReference
open StoredNeeded

def mapRequest (f : ByteArray → ByteArray) (r : Request) : Request := {r with provider := f r.provider}

theorem lookup_map_values [BEq α] (xs : List (α × β)) (f : β → γ) (k : α) :
    (xs.map (fun x => (x.1,f x.2))).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨key,val⟩ := x
    by_cases h : k == key <;> simp [List.lookup_cons,h,ih]

theorem slots_action (rs : List Requirement) (p : List Names) :
    slots rs p = (slots rs []).map (fun x => (x.1,mapRequest (rename p) x.2)) := by
  simp [slots,List.map_flatMap,List.map_map,Function.comp_def,mapRequest,rename]

theorem request_action (rs : List Requirement) (p : List Names) (raw : Nat) :
    request rs p raw = (request rs [] raw).map (mapRequest (rename p)) := by
  rw [request,slots_action rs p, ← List.map_reverse,lookup_map_values]
  rfl

def mapBinding (f : ByteArray → ByteArray) : Binding → Binding
  | .imported r => .imported (mapRequest f r)
  | .exact raw selected => .exact raw (selected.map (mapRequest f))

theorem binding_action (f : ClassView.Format) (rs : List Requirement) (p : List Names)
    (sym : ByteArray) (i raw : Nat) (allow : Bool) :
    binding f rs p sym i raw allow = mapBinding (rename p) (binding f rs [] sym i raw allow) := by
  unfold binding selectedBinding
  rw [request_action rs p]
  cases h : request rs [] raw with
  | none => rfl
  | some r =>
    simp only [Option.map_some,mapRequest]
    split <;> rfl

theorem bindings_action (f : ClassView.Format) (rs : List Requirement) (p : List Names)
    (allow : Bool) (t : MappedVersym.Table) :
    bindings f rs p allow t = (bindings f rs [] allow t).map (mapBinding (rename p)) := by
  change (List.range _).map (fun i => binding f rs p t.symbols i _ allow) =
    ((List.range _).map (fun i => binding f rs [] t.symbols i _ allow)).map _
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  exact binding_action _ _ _ _ _ _ _

end Patchelf.Elf.VersionReference

namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded
def previous (s : Source) (pairs : List Names) :=
  (s.objectData,s.names.map (Array.map fun (tag,name) => (tag,if tag == 1 then StoredNeeded.rename pairs name else name)),
   MappedRequirements.meaning (s.roles.map (·.requirements)) pairs,
   MappedDefinitions.meaning (s.roles.map (·.definitions)), s.roles.map (·.symbols.exports),
   s.roles.map fun r => r.symbols.table?.map (VersionReference.bindings s.view.format
     (r.requirements.map fun e => (e.provider,e.requirement.2)) pairs (!(r.dynamic.2.any (·.1 == 0x6ffffffc)))))


theorem new_meaning (s : Source) (pairs : List Names) : previous s pairs = s.meaning pairs := by
  have empty (n : ByteArray) : rename [] n = n := rfl
  simp [previous,Source.meaning,Source.value,mapNames,meaning,empty,List.map_map,Function.comp_def]
  intro role _
  cases role.symbols.table? with
  | none => rfl
  | some t =>
    simp only [Option.map_some,Option.some.injEq]
    exact VersionReference.bindings_action _ _ _ _ _

theorem value_empty (s : Source) : previous s [] = s.value := by
  have empty (n : ByteArray) : rename [] n = n := rfl
  simp [previous,Source.value,empty]

def oldCheck (source : Option Source) (dst : ByteArray) (pairs : List Names) : Except String Unit := do
  let some before := source | return
  let some after ← elect dst | throw "missing target i386 roles"
  need (previous before pairs == previous after []) "mapped dependency or GNU version meaning changed"

def oldRepair (src dst : ByteArray) (source : Source) (pairs : List Names) : Except String ByteArray := do
  let v ← view dst
  let some layers := v.i386Pages dst | throw "mapped VERNEED repair requires i386"
  let origins ← v.i386ProgramRoles dst layers
  let before := source.roles.map (·.requirements)
  let after ← origins.mapM (atRole v dst layers)
  need (before.length == after.length) "different runtime GNU version roles"
  let mut writes : Words := []
  for (old,new) in before.zip after do
    need (old.length == new.length) "different runtime VERNEED chain length"
    for (a,b) in old.zip new do
      need (a.requirement == b.requirement) "mapped version auxiliaries changed"
      let wanted := StoredNeeded.rename pairs a.provider
      if wanted == b.provider then continue
      let s := b.site.word
      let some code := b.site.choose (wanted,wanted) | throw "replacement unavailable in mapped version pool"
      writes := (s,StoredNeeded.encode v.format 4 code) :: writes
  let direct := emit dst writes
  let notes ← roleNotes src
  let allowed := writes.all fun (s,_) => MappedVersym.pointerAllowed v origins s
  let observed := do
    let seen ← view direct
    let some pages := seen.i386Pages direct | throw "missing i386 object mappings"
    objectValues seen direct pages (← objectLocations seen direct)
  let retainsObjects := observed.toOption == some source.objectData
  let result ← if allowed && retainsObjects && (roleNotes direct).toOption == some notes then pure direct
    else separateChains v dst layers origins before pairs
  let result ← MappedDefinitions.repair (source.roles.map (·.definitions)) result
  if (oldCheck (some source) result pairs).isOk then return result
  MappedVersym.restore (source.roles.map (·.symbols.table?)) result


theorem check_complete (source : Option Source) (pairs : List Names) (dst : ByteArray) :
    oldCheck source dst pairs = checkGoal (source.map (·.goal pairs)) dst := by
  have unedited (s : Source) : s.meaning [] = s.value := (new_meaning s []).symm.trans (value_empty s)
  cases source <;> simp [oldCheck,checkGoal,Source.goal,new_meaning,unedited] <;> rfl

theorem repair_complete (s : Source) (pairs : List Names) (src dst : ByteArray) :
    oldRepair src dst s pairs = repairGoal src dst (s.goal pairs) := by
  simp only [oldRepair,repairGoal,Source.goal,check_complete,Option.map_some] <;> rfl

end Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded
def oldFinish (src candidate : ByteArray) (elected : Option MappedRequirements.Source)
    (pairs : List StoredNeeded.Names) : Except String ByteArray := do
  match MappedRequirements.oldCheck elected candidate pairs with
  | .ok () => return candidate
  | .error reason =>
    let some source := elected | throw reason
    let fixed ← MappedRequirements.oldRepair src candidate source pairs
    if fixed == candidate then throw reason
    checkObservation true (← StoredNeeded.interpret candidate) fixed
    retainForeignOperands src fixed
    MappedRequirements.oldCheck elected fixed pairs
    return fixed

def oldWith (src : ByteArray) (pairs : List StoredNeeded.Names) (page : Nat)
    (fallback : MappedRequirements.Source → Observation → Except String ByteArray) : Except String ByteArray := do
  let source ← MappedRequirements.elect src
  let stored := do
    let bytes ← foreignStored src pairs
    retainForeignOperands src bytes
    oldFinish src bytes source pairs
  match stored with
  | .ok bytes => return bytes
  | .error reason =>
    let some role := source | throw reason
    let _ ← (StoredNeeded.noRuntimeCache src.size).run src
    let original ← StoredNeeded.interpret src
    let wanted := (original.1.map (StoredNeeded.action pairs),original.2)
    let fitting := do
      let out ← match effectivePairs pairs role.dependencies with
        | [] => pure src
        | [(old,name)] => ClassView.replaceSlot src name false page (some old)
        | _ => throw reason
      checkObservation true wanted out
      let realized ← oldFinish src out source pairs
      retainForeignOperands src realized
      return realized
    match fitting with
    | .ok out => return out
    | .error why => (fallback role original).mapError fun _ => why

def oldOccurrences (src : ByteArray) (pairs : List Names) (source : MappedRequirements.Source)
    (original : Observation) : Except String ByteArray := do
  let out := emit src (← occurrencePlan src pairs source)
  let (owners,versions) := original
  checkObservation true (owners.map (action pairs),versions) out
  let result ← oldFinish src out (some source) pairs
  retainForeignOperands src result
  return result

def oldNormal (src : ByteArray) (pairs : List Names) (page : Nat) : Except String ByteArray :=
  oldWith src pairs page fun source (owners,versions) => do
    if let .ok out := oldOccurrences src pairs source (owners,versions) then return out
    let versioned := source.roles.flatMap (fun r => r.requirements.map (·.provider))
    let linked := owners.flatMap fun e => [e.2.1,e.2.2]
    let [(old,text)] := effectivePairs pairs (source.dependencies ++ linked ++ versioned) |
      throw "no single dependency spelling"
    let (writes,reads) ← spellingMaterials src old text source
    let out ← spellBytes src writes reads
    checkObservation true (owners.map (action pairs),versions) out
    MappedRequirements.oldCheck (some source) out pairs
    retainForeignOperands src out
    need (roleNotesCacheFree (← roleNotes src)) "cached dependencies require a cache policy"
    return out


attribute [local irreducible] MappedRequirements.checkGoal MappedRequirements.repairGoal MappedRequirements.Source.meaning MappedRequirements.Source.goal retainForeignOperands checkObservation StoredNeeded.interpret MappedRequirements.elect foreignStored ClassView.replaceSlot StoredNeeded.noRuntimeCache
set_option maxHeartbeats 2500000

theorem finish_complete (e : Option MappedRequirements.Source) :
    oldFinish src dst e pairs = finishGoal src dst (e.map (·.goal pairs)) := by
  cases e with
  | none => simp [oldFinish,finishGoal,MappedRequirements.oldCheck,MappedRequirements.checkGoal] <;> rfl
  | some role =>
    simp only [oldFinish,finishGoal,MappedRequirements.check_complete,MappedRequirements.repair_complete,Option.map_some]
    cases h : MappedRequirements.checkGoal (some (role.goal pairs)) dst with
    | ok ok => cases ok; rfl
    | error reason => rfl

theorem occurrences_complete (s : MappedRequirements.Source) :
    oldOccurrences src pairs s obs = replaceGoal src (s.goal pairs) obs := by
  simp only [oldOccurrences,replaceGoal,MappedRequirements.Source.goal,finish_complete,Option.map_some]

theorem with_complete (k : MappedRequirements.Goal pairs → Observation → Except String ByteArray) :
    oldWith src pairs pg (fun s o => k (s.goal pairs) o) = foreignWithGoal src pairs pg k := by
  simp only [oldWith,foreignWithGoal,finish_complete]
  cases e : MappedRequirements.elect src with
  | error reason => rfl
  | ok item =>
    cases item <;> simp only [Bind.bind,Except.bind,Option.map_none,Option.map_some,MappedRequirements.Source.goal] <;> first | rfl | split <;> simp_all only <;> try rfl

theorem normal_complete (src : ByteArray) (pairs : List Names) (pg : Nat) :
    oldNormal src pairs pg = foreignReplaceWithSpelling src pairs pg := by
  unfold oldNormal foreignReplaceWithSpelling
  rw [← with_complete]
  simp only [occurrences_complete,MappedRequirements.check_complete,
    MappedRequirements.Source.goal,Option.map_some]
  congr 1

end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.normal_complete
