import CoupledVersion
import PolicyAbsent
open Patchelf Elf ClassView StoredPreflight MappedPathSet
namespace CoupledVersion

private theorem emptyRoles (needs : AbsentVersym.Absent s 0x6ffffffe)
    (uses : AbsentVersym.Empty s) : EmptyRoles s := by
  intro w hw r hr
  refine ⟨?_,uses w hw r hr⟩
  simpa only [Array.isEmpty_iff,Array.filter_eq_empty_iff,Array.any_eq_false'] using needs w hw r hr

theorem retained (old : pathNameSource src = .ok (some s))
    (new : pathNameSource out = .ok (some t)) (policy : policies t = policies s)
    (before : EmptySections s.view) (after : EmptySections t.view)
    (slots : AbsentVersym.Absent s 0x6ffffff0) (needs : AbsentVersym.Absent s 0x6ffffffe) :
    PathVersionNeeds.check src s out t = .ok () := by
  have fresh := AbsentVersym.transfer old new policy (k:=0x6ffffffe) (by decide) (by decide) needs
  obtain ⟨a,b⟩ := AbsentVersym.both old new policy slots
  have shape := congrArg (fun ws => ws.map fun (p,rs) => (p,rs.length)) (congrArg Prod.snd policy)
  refine plainVersions src out s t (emptyRoles needs a) after before (emptyRoles fresh b) ?_
  simpa [worldShape,policies,List.map_map,Function.comp_def] using shape

private def noSections (v : View) : Except String (PLift (EmptySections v)) := do
  if h : v.sections.zipIdx.toList.all (fun a => a.1.kind != 0x6ffffffe) = true then
    return ⟨fun a ha => by simpa using List.all_eq_true.mp h a ha⟩
  throw "registered section VERNEED"

private def absent (s : PathNameSource) (tag : Nat) : Except String (PLift (AbsentVersym.Absent s tag)) := do
  if h : s.worlds.all (fun w => w.2.all fun r => !(r.rows.any (·.1 == tag))) = true then
    return ⟨fun w hw r hr => by simpa using List.all_eq_true.mp (List.all_eq_true.mp h w hw) r hr⟩
  throw "registered original version tag"

/-- vf is the layout model's predicted view. The target election and policies
    are already proved by the enclosing name/policy constructor. -/
def original (vf : View) (source : pathNameSource src = .ok (some s))
    (target : pathNameSource out = .ok (some t)) (view : t.view = vf)
    (policy : policies t = policies s) :
    Except String (PLift (PathVersionNeeds.check src s out t = .ok ())) := do
  let ⟨before⟩ ← noSections s.view
  let ⟨after⟩ ← noSections vf
  let ⟨slots⟩ ← absent s 0x6ffffff0
  let ⟨needs⟩ ← absent s 0x6ffffffe
  return ⟨retained source target policy before (view ▸ after) slots needs⟩
end CoupledVersion
#print axioms CoupledVersion.original
