import Tags
open Patchelf Elf ClassView MappedPathSet CLI
namespace DefinedPool

def coordinates (b : ByteArray) (s : PathNameSource) (a : DefinitionArea)
    (tableVA poolVA : Nat) (r : PathNameRole) : Prop :=
  versionDefinitionTagValue r.rows 0x6ffffffc=.ok tableVA ∧
  versionDefinitionTagValue r.rows 5=.ok poolVA ∧
  versionDefinitionTagValue r.rows 0x6ffffffd=.ok a.count ∧
  s.view.runtimeOrigin (some r.layers) b tableVA a.table.len=.ok a.table ∧
  s.view.runtimeOrigin (some r.layers) b poolVA r.pool.size=.ok a.strings

private instance [DecidableEq α] (x : Except ε α) (a : α) : Decidable (x=.ok a) := by
  cases x with
  | error => exact isFalse (by intro h; cases h)
  | ok v => exact decidable_of_iff (v=a) (by simp)

instance : Decidable (coordinates b s a t p r) := by unfold coordinates; infer_instance

structure Entry (b : ByteArray) (e : ElfFile) where
  roles : PathNameSource
  area : DefinitionArea
  names : Array (Nat × ByteArray)
  source : pathNameSource b=.ok (some roles)
  absent : ((ResolutionCache.cacheOwner b e).toOption == some none)=true
  machine : e.header.machine=183
  valid : validateImageSections b e=.ok ()
  extra : extraTags roles ≠ []
  allDefs : (extraTags roles).all verdefTag=true
  declared : roles.view.definitionArea b=.ok area
  counted : definitionNames roles.view.format (area.table.bytes b) area.count ⟨area.strings.bytes b⟩=.ok names
  roots : ∀ w ∈ roles.worlds, ∀ r ∈ w.2, Roots b roles area r

private def demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def fromOriginal (b : ByteArray) (e : ElfFile) : Except String (Entry b e) := do
  let ⟨q,hq⟩ ← StoredNeeded.marked (pathNameSource b)
  let ⟨s,hs⟩ ← StoredNeeded.stored q
  let ⟨area,declared⟩ ← StoredNeeded.marked (s.view.definitionArea b)
  let ⟨names,counted⟩ ← StoredNeeded.marked
    (definitionNames s.view.format (area.table.bytes b) area.count ⟨area.strings.bytes b⟩)
  let some defs := s.view.sections[area.index]? | throw "no declared version owner"
  let some pool := s.view.sections[defs.link]? | throw "no linked pool"
  let ⟨allWorlds⟩ ← demand ((s.worlds.all fun w => w.2.all fun r =>
    decide (coordinates b s area defs.addr pool.addr r))=true) "different runtime backing, count or address"
  let tags := extraTags s
  let ⟨extra⟩ ← demand (tags ≠ []) "no additional version permission needed"
  let ⟨allDefs⟩ ← demand (tags.all verdefTag=true) "unclassified dynamic tag"
  let ⟨absent⟩ ← demand (((ResolutionCache.cacheOwner b e).toOption == some none)=true) "cache owner"
  let ⟨machine⟩ ← demand (e.header.machine=183) "machine"
  let ⟨valid⟩ ← demand (validateImageSections b e=.ok ()) "invalid sections"
  return ⟨s,area,names,hq.trans (congrArg Except.ok hs),absent,machine,valid,extra,allDefs,
    declared,counted,fun w hw r hr => ⟨defs.addr,pool.addr,of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp allWorlds w hw) r hr)⟩⟩

theorem Entry.permissions (q : Entry b e) :
    supported q.roles true = false ∧ supported q.roles true true = true := by
  simp only [tagInventory,Bool.false_and,Bool.true_and]
  exact ⟨by cases h : extraTags q.roles with
            | nil => exact (q.extra h).elim
            | cons => rfl, q.allDefs⟩

theorem Entry.observation (q : Entry b e) :
    definedPoolReads b q.roles=.ok (⟨q.area.index,q.area.table.bytes b,q.names⟩,
      q.area.table :: q.names.toList.map (fun (i,n) => versionNameSpan q.area.strings i n)) :=
  acquired q.declared (by simp [DefinitionArea.denote,q.counted,bind,Except.bind,pure,Except.pure]) q.roots

attribute [local irreducible] pathNameSource validateImageSections ResolutionCache.cacheOwner
  definedPoolReads supported cleanup check keepsPathSuffix PathOccurrences.check parse

theorem Entry.reaches (q : Entry b e) (place : PathNameSource → Except String ByteArray)
    (failed : place q.roles=.error why) :
    moveOrdinaryPoolUsing b e raw place true true=.error why := by
  simp only [moveOrdinaryPoolUsing,q.absent,q.machine,q.valid,q.source,q.permissions.1,
    q.permissions.2,q.observation,failed,need,bind,Except.bind,pure,Except.pure,Except.mapError,
    Functor.map,Except.map,beq_self_eq_true,ite_true,Bool.not_false,Bool.true_and]

theorem Entry.nonGrowing (q : Entry b e) (place : PathNameSource → Except String ByteArray) :
    moveOrdinaryPoolUsing b e raw place false true=.error "unsupported moved-pool cleanup source" := by
  simp [moveOrdinaryPoolUsing,q.absent,q.machine,q.valid,q.source,q.permissions.1,need,bind,Except.bind,
    pure,Except.pure,Except.mapError]

end DefinedPool
