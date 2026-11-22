import Accepted
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded RoleAppend
namespace StoredReadIndex

def post (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile) (s : PathNameSource)
    (arg named raw : ByteArray) : Except String ByteArray := do
  let (ready,_) ← pathOrNeededBytes a opts src raw
  (validateBytes ready).mapError (fun err => err.message)
  let some t ← pathNameSource ready | throw "missing published ADD roles"
  need (noDefs t) "unexpected published version definitions"
  acceptMeaning src ready s t (expected arg s)
  let final := (← (parse ready).mapError parseErrorMessage).elf
  need ((← Run.dynStrings final .runpath) == [named] && (← Run.dynStrings final .rpath).isEmpty) "named ADD request differs"
  for tag in [DynTag.needed,.soname] do
    need ((← Run.dynStrings e tag) == (← Run.dynStrings final tag)) "changed named ADD dependency or SONAME"
  return ready

def election (src arg : ByteArray) (s : PathNameSource) (p : Plan) (goals : Array ByteArray)
    (check : ByteArray → Except String ByteArray) : Except String ByteArray := do
  let run := fun permit => storedFromPlan src arg p goals permit >>= check
  match run (fun _ _ => true) with
  | .ok ready => return ready
  | .error first =>
    let fields := (p.sites.toList.map PathIndex.field).eraseDups
    let .ok reads := objectProtectionAt src s (.ok fields) | throw first
    let reads := reads.filter fun r => fields.any (·.overlaps r)
    if reads.isEmpty then throw first
    (run fun f i => decide (Licensed src [(f,encode p.format f.len i)] reads)).mapError fun _ => first

attribute [local irreducible] storedFromPlan pathOrNeededBytes validateBytes pathNameSource acceptMeaning parse Run.dynStrings objectProtectionAt StoredNeeded.Licensed
theorem afterPlan (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile)
    (s : PathNameSource) (arg named : ByteArray) (p : Plan) (site : PathIndex)
    (gate : (!opts.forceRpath && a.flags.isEmpty && a.values.all (fun (k,_) => k == "--add-rpath" || k == "--output") &&
      !arg.isEmpty && !arg.data.contains 0)=true) (defs : noDefs s=true)
    (role : (rolesOf s).all (fun r => (paths r.strings).size == 1 &&
      (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.isSome)=true)
    (siteAt : namedAppendIndex? e s.view.format=some site)
    (prep : prepare src s 29 (keepInPlace:=true)=.ok p)
    (shared : p.sites.any (fun r => r.field == site.field && r.old == site.old)=true) :
    storedRoleAppend a opts src e s arg named =
      election src arg s {p with sites:=p.sites.push site} ((goalsFor s arg).push named) (post a opts src e s arg named) := by
  unfold storedRoleAppend election post noDefs expected goalsFor request
  simp only [noDefs,←rolesOf.eq_def] at defs
  simp only [←rolesOf.eq_def,gate,defs,role,siteAt,prep,shared,need,if_true,bind,Except.bind,pure,Except.pure]
  rfl

theorem fallback {ready : ByteArray} (src arg : ByteArray) (s : PathNameSource) (p : Plan) (goals : Array ByteArray)
    (check : ByteArray → Except String ByteArray)
    (selected : storedFromPlan src arg p goals=.ok raw)
    (denied : ∀ y, check raw ≠ .ok y)
    (objects : objectProtectionAt src s (.ok (p.sites.toList.map PathIndex.field).eraseDups)=.ok all)
    (reads : keep = all.filter (fun r => (p.sites.toList.map PathIndex.field).eraseDups.any (·.overlaps r)))
    (live : keep.isEmpty=false)
    (retry : storedFromPlan src arg p goals (fun f i => decide (Licensed src [(f,encode p.format f.len i)] keep))=.ok out)
    (good : check out=.ok ready) : election src arg s p goals check=.ok ready := by
  obtain ⟨why,h⟩ : ∃ why, check raw = .error why := by
    cases h : check raw with
    | error why => exact ⟨why,rfl⟩
    | ok y => exact False.elim (denied y h)
  simp only [election,selected,bind,Except.bind,h,objects,←reads,live,Bool.false_eq_true,if_false,retry,good,Except.mapError,pure,Except.pure]
end StoredReadIndex
#print axioms StoredReadIndex.afterPlan
#print axioms StoredReadIndex.fallback
