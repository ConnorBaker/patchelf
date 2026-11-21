import Patchelf.Elf.ClassPathSlot
open Patchelf Patchelf.Elf ClassView MappedRequirements
namespace RoleComparison
def oldMeaning (s : Source) (pairs : List StoredNeeded.Names) :=
  (s.objectData,s.names.map (Array.map fun (tag,name) => (tag,if tag == 1 then StoredNeeded.rename pairs name else name)),
   MappedRequirements.meaning (s.roles.map (·.requirements)) pairs,
   MappedDefinitions.meaning (s.roles.map (·.definitions)), s.roles.map (·.symbols.exports),
   s.roles.map fun r => r.symbols.table?.map (VersionReference.bindings s.view.format
     (r.requirements.map fun e => (e.provider,e.requirement.2)) pairs (!(r.dynamic.2.any (·.1 == 0x6ffffffc)))))


theorem source_eq (s : Source) (pairs) : s.meaning pairs = oldMeaning s pairs := rfl
def oldVersions (src : ByteArray) := (do
  let v ← view src
  let linked ← PathVersionNeeds.sections src v
  let worlds ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let values ← worlds.mapM fun (page,layers,origins) => do
    let roles ← origins.mapM fun origin => do
      let r ← MappedRequirements.readRole v src layers origin
      return {r with strings := r.strings.filter fun (tag,_) => !pathTag tag}
    let observed : MappedRequirements.Source := ⟨v,layers,#[],roles,[],[]⟩
    return (page,oldMeaning observed [])
  return (linked,values) : Except String _)


def filtered (r : Role) := {r with strings := r.strings.filter fun (tag,_) => !pathTag tag}

private theorem mapped {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → m β) (g : β → γ) (xs : List α) :
    xs.mapM (fun x => g <$> f x) = List.map g <$> (xs.mapM f : m (List β)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.mapM_cons, ih, map_bind, bind_map_left]

private theorem filtered_meaning (v : View) (layers : List LoadPages) (rs : List Role) :
    oldMeaning ⟨v,layers,#[],rs.map filtered,[],[]⟩ [] =
    ([], #[] :: rs.map (fun r => r.strings.filter fun (tag,_) => !pathTag tag),
      rolesMeaning v.format rs []) := by
  simp [oldMeaning, Source.names, filtered, rolesMeaning, List.map_map, List.map_cons,
    StoredNeeded.rename, Function.comp_def]

private def pad (w : Nat × List (Array (Nat × ByteArray)) × α) :=
  (w.1, ([] : List ObjectValue), #[] :: w.2.1, w.2.2)

theorem readers (src : ByteArray) :
    oldVersions src = (fun (linked,ws) => (linked,ws.map pad)) <$> mipsPathVersions src := by
  unfold oldVersions mipsPathVersions
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  congr 1
  funext v
  congr 1
  funext linked
  congr 1
  funext worlds
  rw [← Functor.map_map (List.map pad) (Prod.mk linked)]
  congr 1
  rw [← mapped]
  congr 1
  funext ⟨page,layers,origins⟩
  simp only [Functor.map_map]
  change _ <$> origins.mapM (fun o => filtered <$> readRole v src layers o) = _
  rw [mapped (readRole v src layers) filtered]
  simp only [Functor.map_map]
  congr 1
  funext rs
  exact congrArg (Prod.mk page) (filtered_meaning v layers rs)

private theorem prod_beq [BEq α] [BEq β] (a c : α) (b d : β) :
    ((a,b) == (c,d)) = ((a == c) && (b == d)) := rfl

private theorem pad_beq [BEq α] (x y : Nat × List (Array (Nat × ByteArray)) × α) :
    (pad x == pad y) = (x == y) := by
  cases x with | mk p x =>
    cases y with | mk q y =>
      cases x; cases y
      simp [pad, prod_beq, List.cons_beq_cons]

private theorem pads_beq [BEq α] (xs ys : List (Nat × List (Array (Nat × ByteArray)) × α)) :
    (xs.map pad == ys.map pad) = (xs == ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> simp [List.cons_beq_cons, pad_beq, ih]

theorem checks (src dst : ByteArray) :
    (do let a ← oldVersions src; let b ← oldVersions dst
        need (a == b) "MIPS version or symbol meaning changed") =
    (do let a ← mipsPathVersions src; let b ← mipsPathVersions dst
        need (a == b) "MIPS version or symbol meaning changed") := by
  simp only [readers]
  cases mipsPathVersions src with
  | error => rfl
  | ok a =>
    cases mipsPathVersions dst with
    | error => rfl
    | ok b => rcases a with ⟨_,xs⟩; rcases b with ⟨_,ys⟩
              simp [Functor.map, Except.map, bind, Except.bind, prod_beq, pads_beq]

def oldSet (input : ByteArray) (text : ByteArray) (force : Bool)
    (interp : Option ByteArray) (page : Nat) (keepOld : Bool) : Except String ByteArray := do
  let v ← view input
  if !force && interp.isNone then
    if let .ok target := StoredRunpath.setWithCapacity v input text then return target
    if StoredRunpath.samePath input text then return input
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    let source ← match interp with
      | some ip => if ip.isEmpty then pure input else v.setInterpreter input ip
      | none => pure input
    let tag := if force then 15 else 29
    match replaceSlot source text force page (versionedMips := interp.isNone && !keepOld) with
    | .ok out => return out
    | .error why =>
      if linuxMips32 source && interp.isNone && !keepOld && !text.isEmpty && !appendedPath refs tag text then
        let versions ← oldVersions source
        let cleaned ← mipsPathSource (← view source) source false
        let out ← insertDynamicString cleaned text tag false none page false true (mipsPath := true)
        let visible := (StringTable.findNullFrom text 0 0).getD text
        retainMipsRoles source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
        need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← oldVersions out)) "MIPS version or symbol meaning changed"
        retainRuntimeRelocations source out
        return out
      unless appendedPath refs tag text do throw why
    let out ← insertDynamicString source text tag false none page keepOld true
    retainedPathStorage (← view source) (← view out) source out
    return out
  else insertPath input text force interp page keepOld


private theorem compared [BEq α] [BEq β]
    (a b : β × List (Nat × List (Array (Nat × ByteArray)) × α)) :
    ((a.1,a.2.map pad) == (b.1,b.2.map pad)) = (a == b) := by
  rw [prod_beq, pads_beq]
  rfl

attribute [local irreducible] view StoredRunpath.setWithCapacity StoredRunpath.samePath View.dynamicStrings
  replaceSlot linuxMips32 appendedPath mipsPathSource insertDynamicString retainMipsRoles mipsPathObjects
  retainRuntimeRelocations retainedPathStorage insertPath View.setInterpreter mipsPathVersions

theorem set_eq (src text : ByteArray) (force : Bool) (ip : Option ByteArray) (page : Nat) (keep : Bool) :
    oldSet src text force ip page keep = setClassPath src text force ip page keep := by
  unfold oldSet setClassPath
  simp only [readers, bind_map_left, compared]
  rfl
