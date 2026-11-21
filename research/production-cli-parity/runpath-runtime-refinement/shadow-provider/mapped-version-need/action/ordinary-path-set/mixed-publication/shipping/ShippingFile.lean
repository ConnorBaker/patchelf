import ShippingPublic
import OutputFrame
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement
namespace Mixed
private theorem pureIO (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl
private theorem operands {v : View} (hv : view b = .ok v) (abi : v.linuxI386 b = true)
    (keep : retainForeignOperands b d = .ok ()) : retainRuntimeRelocations b d = .ok () := by
  cases h : b == d with
  | true => simp [retainRuntimeRelocations,h,pure,Except.pure]
  | false =>
    unfold retainForeignOperands at keep
    simp only [h,Bool.false_eq_true,if_false,hv,okBind] at keep
    simp only [pure_bind,abi,if_true] at keep
    obtain ⟨u,run,_⟩ := getBind keep
    cases u
    exact run


private theorem pure_publish (opt : Options) (file : System.FilePath)
    (foreign : linuxMips32 b = false) :
    publishPathFile (args false) opt file b d = (do
      publishFlagFile (args false) opt file b d none
      if b != d then warnKeptSymbol b d) := by
  have no : ordinaryI386Imports (args false) b = none := rfl
  have yes : (args false).ordinaryPathSet = false := rfl
  have path : ((args false).pathValue "--set-rpath").isSome = true := rfl
  simp [path,publishPathFile,yes,no,publishedMipsRoles,retainMipsRoles,foreign,pure,Except.pure,IO.ofExcept]
  try rfl

set_option smartUnfolding false
set_option linter.unusedSimpArgs false
theorem finish_public (opt : Options) (file : System.FilePath) (mode : opt.forceRpath = false)
    (header : b[4]? = some 1) (foreign : linuxMips32 b = false)
    (orig : elect b = .ok (some s)) (seen : view b = .ok v) (abi : v.linuxI386 b = true)
    (rd : interpret b = .ok obs) (one : effectivePairs names s.dependencies = [(old,text)])
    (req : fixedPath s (some (29,"$ORIGIN/a".toUTF8)) names = .ok ())
    (evidence : PathOccurrences.evidence b "$ORIGIN/a".toUTF8 false = .ok (.registered none))
    (physical : (resources b ws).isOk)
    (selection : foreignReplaceWithSpelling b names 4096 = .ok (emit b ws)) :
    publishPathOrNeeded (args false) opt file b (emit b ws) = (do
      written (opt.outputPath.getD file) (emit b ws)
      if b != emit b ws then warnKeptSymbol b (emit b ws)) := by
  let out := emit b ws
  obtain ⟨a,_,op⟩ := winner_checked orig rd one selection
  have roles := published_roles orig req a
  cases h : resources b ws with
  | error why => rw [h] at physical; contradiction
  | ok facts =>
    obtain ⟨⟨ss,l,r⟩,ob,oa⟩ := facts.down
    have rr : (noRuntimeCache b.size).run (emit b ws) = .ok ((),ss) := by simpa only [emit_size] using r
    have cache : cachePublication b (emit b ws) (fun _ => .error "") = .ok (emit b ws) := by
      unfold cachePublication
      by_cases differs : ((b[4]? == some 1 || b[5]? == some 2) && b != emit b ws) = true <;> simp [differs,l,rr,pure,Except.pure,bind,Except.bind]
    have reloc := operands seen abi op
    have done := published opt file mode header evidence ob oa roles
    unfold publishPathOrNeeded
    simp only [cache,IO.ofExcept,pureIO]
    change (do IO.ofExcept (retainRuntimeRelocations b (emit b ws)); IO.ofExcept (retainForeignOperands b (emit b ws)); publishPathFile (args false) opt file b (emit b ws)) = _
    simp only [reloc,op,IO.ofExcept,pureIO,pure_publish opt file foreign,done]
    try rfl
end Mixed
