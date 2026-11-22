import Elected
import DirectRetention
import ObjectAcquisition
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI SourceWindow StoredPreflight
namespace OriginalSelection
local instance : StoredSections.RowRequest := StoredSections.preserveRpath
attribute [local instance] byteArrayLawfulBEq
deriving instance DecidableEq for PathNameMeaning

def packageObjects (b : ByteArray) := do
  let some s ← pathNameSource b | throw "missing path roles"
  initialObjectsAt b s

def care := FileConsumer.retain "declared package object" packageObjects

private theorem retained {α : Type} [BEq α] [ReflBEq α] (label : String) (read : ByteArray → Except String α)
    (src out : ByteArray) {x : α} (before : read src = .ok x) (after : read out = .ok x) :
    (FileConsumer.retain label read).check src out = .ok () := by
  simp only [FileConsumer.retain,before,after,Bind.bind,Except.bind,beq_self_eq_true]
  cases src == out <;> rfl

private theorem kept (opts : Options) (src out : ByteArray) (s t : PathNameSource) (old : InitialObjectMeaning)
    (enrolled : opts.consumers = [care]) (before : pathNameSource src = .ok (some s))
    (after : pathNameSource out = .ok (some t)) (oldRead : initialObjectsAt src s = .ok old)
    (newRead : initialObjectsAt out t = .ok old) : checkFileContext opts src out = .ok () := by
  have a : packageObjects src = .ok old := by simp [packageObjects,before,oldRead,Bind.bind,Except.bind]
  have b : packageObjects out = .ok old := by simp [packageObjects,after,newRead,Bind.bind,Except.bind]
  unfold checkFileContext
  rw [enrolled]
  change (care.check src out >>= fun _ => Except.ok ()) = _
  rw [show care.check src out = .ok () from retained _ packageObjects _ _ a b]
  rfl

def prepare (src raw : ByteArray) (ws : Words) (dest file : String) (opts : Options)
    (mode : opts.forceRpath = false) (enrolled : opts.consumers = [care]) : Except String (PLift
    (pathOrNeededBytes (packageArgs raw dest file) opts src (emit src ws) = .ok (emit src ws, some (emit src ws)) ∧
    checkFileContext opts src (emit src ws) = .ok ())) := do
  let r ← StoredDispatch.resolve src ws raw
  let s := r.original
  let t := r.fresh
  let expected := StoredDispatch.storedResult raw s.meaning
  let ⟨goal,hg⟩ ← marked (PathOccurrences.goal src s raw false)
  let ⟨wanted⟩ ← StoredSections.demand (goal = expected) "stored rows miss the original occurrence request"
  let ⟨change⟩ ← StoredSections.demand (normalize s.meaning ≠ expected) "unchanged occurrence request"
  let ⟨profile⟩ ← StoredSections.demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 ∧
    raw.data.contains 0 = false ∧ hasRequestRole s raw = true) "requires a plain AArch64 path request"
  let ⟨readable⟩ ← StoredSections.demand (s.worlds.any (fun (_,rs) => rs.any (fun role =>
    role.strings.any (fun (tag,x) => pathTag tag && x.isNone))) = false) "unreadable original mapped path"
  let ⟨secs⟩ ← StoredSections.demand (s.view.sections.zipIdx.toList.all (fun a => a.1.kind != 0x6ffffffe) = true)
    "linked version need"
  let ⟨absent⟩ ← StoredSections.demand (s.worlds.all (fun w => w.2.all (fun role =>
    (role.rows.filter (·.1 == 0x6ffffffe)).isEmpty && role.uses.isEmpty)) = true) "version or relocation demands"
  let ⟨v,before⟩ ← marked (view src)
  let ⟨fmt,fmtRead⟩ ← marked (identify src)
  let ⟨metadata⟩ ← StoredSections.demand (Licensed src ws (DormantFrame.footprint src fmt)) "changed view fields"
  let ⟨reloc,os⟩ ← RetainedDirect.original src ws v before ((DormantFrame.view_emit_footprint _ _ _ fmtRead metadata).trans before)
  let ⟨ds,tail,placed⟩ ← tails src ws
  let ⟨old,originalObjects,objects⟩ ← NonemptyObjects.fromOriginal src ws s
  have freshObjects := objects t r.selectors.view r.selectors.linked (keys r.selectors)
  return ⟨by
    obtain ⟨a,b,first,last,same,_⟩ := os
    have changed : emit src ws ≠ src := by
      intro same
      have identical : r.original = r.fresh := Option.some.inj (Except.ok.inj ((same ▸ r.after).symm.trans r.before)) |>.symm
      exact change ((congrArg (fun z : PathNameSource => normalize z.meaning) identical).trans r.effect)
    have reg : PathOccurrences.evidence src raw false = .ok (.registered (some s)) := by
      have orig : pathNameSource src = .ok (some s) := r.before
      simp [PathOccurrences.evidence,orig,readable,pure,Except.pure];rfl
    have oldRoles : EmptyRoles s := fun w hw role hr => Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp absent w hw) role hr)
    have sec : EmptySections s.view := fun a m => by simpa using List.all_eq_true.mp secs a m
    have shape : worldShape t = worldShape s := by
      have e := congrArg (List.map fun (p : Nat × List (VersionSupport.ObjectKey × Bool)) => (p.1,p.2.length)) r.selectors.mapped
      simpa only [worldShape,roster,List.map_map,Function.comp_def,List.length_map] using e
    have version := plainVersions src (emit src ws) s t oldRoles r.selectors.view sec (oldAbsence r.selectors oldRoles) shape
    constructor
    · exact publishPair raw src _ s t dest file opts profile.1 profile.2.1 profile.2.2.1 changed profile.2.2.2.1 mode
        reg profile.2.2.2.2 r.after (hg.trans (congrArg Except.ok (wanted.trans r.effect.symm))) tail placed reloc
        ⟨a,b,first,last,same⟩ version ⟨old,originalObjects,freshObjects⟩ true
    · exact kept opts src _ s t old enrolled r.before r.after originalObjects freshObjects⟩
end OriginalSelection
#print axioms OriginalSelection.prepare
