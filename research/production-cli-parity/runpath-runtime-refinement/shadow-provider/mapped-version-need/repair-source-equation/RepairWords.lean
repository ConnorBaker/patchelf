import Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded

abbrev wanted (pairs : List Names) (a : Entry) := (pairs.reverse.lookup a.provider).getD a.provider

structure WordChoice (v : View) (origins : List Nat) (pairs : List Names) (a b : Entry) (code : Nat) : Prop where
  same : (a.requirement == b.requirement) = true
  change : (wanted pairs a == b.provider) = false
  clear : (v.exclusive b.site.word && !v.ehdr.overlaps b.site.word && !v.sht.overlaps b.site.word &&
    !v.pht.overlaps b.site.word && origins.all (fun p => !(Span.mk p v.pht.len).overlaps b.site.word)) = true
  spell : b.site.choose (wanted pairs a,wanted pairs a) = some code

theorem repair_two (sh : view src = .ok oldView) (dh : view candidate = .ok v)
    (world : v.i386Pages candidate = some ls) (elected : v.i386ProgramRoles candidate ls = .ok [p,q])
    (before : roles oldView src = .ok [[a],[b]])
    (main : atRole v candidate ls p = .ok [u]) (opened : atRole v candidate ls q = .ok [w])
    (left : WordChoice v [p,q] pairs a u c) (right : WordChoice v [p,q] pairs b w d) :
    repair src candidate pairs = MappedVersym.restore src
      (emit candidate [(w.site.word,encode v.format 4 d),(u.site.word,encode v.format 4 c)]) := by
  unfold repair
  simp only [sh,dh,world,elected,before,List.mapM_cons,List.mapM_nil,main,opened,Bind.bind,Except.bind,
    pure,Except.pure,List.zip_cons_cons,List.zip_nil_left,List.forIn_cons,List.forIn_nil]
  have lc := left.clear
  have rc := right.clear
  simp at lc rc
  simp [need,left.same,right.same,left.change,right.change,lc,rc,
    left.spell,right.spell,pure,Except.pure]

end Patchelf.Elf.MappedRequirements
