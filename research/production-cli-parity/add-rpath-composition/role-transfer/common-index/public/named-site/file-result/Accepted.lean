import PublicBytes
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded StoredPreflight
namespace RoleAppend
attribute [local instance] ClassView.byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning

def check (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then pure ⟨h⟩ else throw msg

def noDefs (s : PathNameSource) := !s.view.sections.any (·.kind == 0x6ffffffd) &&
  !(s.linked.toList ++ s.worlds.flatMap Prod.snd).any (fun r => r.rows.any (fun row => verdefTag row.1))

/-- Read original object, version and import resources, and compare the finite
    scalar-policy predictions already produced by the original role interpreter. -/
def retained (q : Receipt src arg out) (t : PathNameSource)
    (after : pathNameSource out=.ok (some t)) (effect : normalize t.meaning=expected arg q.source)
    (same : SameSelectors q.source t) :
    Except String (PLift (noDefs q.source=true ∧ noDefs t=true ∧
      acceptMeaning src out q.source t (expected arg q.source)=.ok ())) := do
  let ⟨defs⟩ ← check (noDefs q.source=true ∧ noDefs t=true) "source or predicted version definitions"
  let ⟨numeric⟩ ← check ((policies t == policies q.source)=true) "predicted numeric policy differs"
  let ⟨objects,se,rs⟩ ← acquire src q.words q.source
  return ⟨defs.1,defs.2,by
    have keys := StoredPreflight.keys same
    have shape : worldShape t = worldShape q.source := by
      simpa [worldShape,objectWorldKeys,List.map_map,Function.comp_def] using
        congrArg (List.map (fun p : Nat × List VersionSupport.ObjectKey => (p.1,p.2.length))) keys
    have versions := plainVersions src out q.source t rs same.view se (oldAbsence same rs) shape
    obtain ⟨old,h₁,h₂⟩ := noObjects _ _ same.view same.linked keys objects
    rw [←q.emitted] at h₂
    have oldRead : initialObjects src=.ok old := by
      simp [initialObjects,q.elected,h₁,bind,Except.bind]
    have newRead : initialObjects out=.ok old := by
      simp [initialObjects,after,h₂,bind,Except.bind]
    have agreement : retainObjectValues src out old old = .ok () := by simp [retainObjectValues];rfl
    have eqReq : (normalize t.meaning == expected arg q.source)=true := by
      rw [effect]; exact BEq.rfl
    cases h : out == src <;>
      simp [acceptMeaning,eqReq,numeric,retainChanged,h,q.kept.1,oldRead,newRead,agreement,
        versions,need,bind,Except.bind,pure,Except.pure]⟩
end RoleAppend
