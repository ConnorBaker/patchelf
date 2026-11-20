import FixedRole
import Cleanup
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet FirstStage
namespace ChangedRole
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning

theorem changedChoice (src out path : ByteArray) (v w : View) (a b : Span) (pool bytes : ByteArray)
    (ha pa sa na hb pb sb nb : Nat) (mode : Bool) (area : Span) (ordinary : Except String ByteArray) :
    let original := roleAt a pool (originalRows ha pa sa na) #[]
    let before := single v original
    let target := single w (roleAt b bytes (newRows hb pb sb nb (pathCode mode)) #[(pathCode mode,some path)])
    path.isEmpty = false →
    pathNameSource src = .ok (some before) →
    pathNameSource out = .ok (some target) →
    pools src before = .ok [(original,area)] →
    retainRuntimeRelocations src out = .ok () →
    ordinary = .ok out →
    chooseSet src (some before) path mode ordinary = .ok out ∧ src ≠ out ∧
      normalize target.meaning = setMeaning before.meaning path mode := by
  intro original before target nonempty initial final poolRead retained produced
  have effect : normalize target.meaning = setMeaning before.meaning path mode :=
    (modelPolicy v w a b pool bytes path ha pa sa na hb pb sb nb mode).resolve_right
      (fun h => by simp [nonempty] at h)
  have policiesEq : policies target = policies before := policyEq .. 
  have miss : (normalize before.meaning == setMeaning before.meaning path mode) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have n := congrArg (fun m : PathNameMeaning => (m.linked[0]?).map Array.size) (eq_of_beq h)
    cases mode <;> simp [before,original,single,roleAt,normalize,mapStrings,PathNameSource.meaning,setMeaning,
      paths,pathTag,nonempty] at n
  have role : hasRequestRole before path = true := by simp [hasRequestRole,before,single]
  have clean : (cleanup src before out).toOption.getD out = out :=
    cleanupNoPaths _ _ _ original area poolRead ha pa sa na rfl
  have rel : retainChanged src out = .ok () := by unfold retainChanged; split; rfl; exact retained
  have checked : check src before path mode out = .ok out := by
    unfold check
    simp [role,final,effect,policiesEq,rel,need,Pure.pure,Except.pure,Bind.bind,Except.bind]
  have notSame : src ≠ out := by
    intro same; rw [←same,initial] at final
    have m := Option.some.inj (Except.ok.inj final)
    have actual : normalize before.meaning = setMeaning before.meaning path mode := m ▸ effect
    simp [actual] at miss
  have rejected : (check src before path mode src).isOk = false := by
    simp [check,role,initial,miss,need,Except.isOk,Except.toBool,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine ⟨?_,notSame,effect⟩
  unfold chooseSet
  cases h : check src before path mode src with
  | ok found => simp [h,Except.isOk,Except.toBool] at rejected
  | error _ => simp [h,produced,finish,clean,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ChangedRole
#print axioms ChangedRole.changedChoice
