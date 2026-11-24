import Admission
import LiteralNix
namespace Editor.SearchPath
theorem shrinkAt1707 [Monad m] (ask : ByteArray → m Bool) (path : ByteArray)
    (needs allowed : List ByteArray) (logger : Option (ByteArray → m Unit)) :
    at1707 ask path needs allowed logger = shrink ask path needs allowed logger := rfl
end Editor.SearchPath
namespace Fit.Before
theorem priorFile (src : ByteArray) (text : String) (x : {out // Fit.Published src out text})
    (old : qualify src text = .ok x) : Fit.qualify src text = .ok x := by
  cases h : qualifiedAction false src text with
  | error e => simp [qualify,h,Except.map] at old
  | ok before =>
    have compared := allPrevious false src text h
    cases hn : Fit.qualifiedAction false src text with
    | error e => rw [hn] at compared; contradiction
    | ok after =>
      rw [hn] at compared
      simp only [qualify,h,Except.map] at old
      have original := congrArg Subtype.val (Except.ok.inj old)
      simp only [Fit.qualify,hn,Except.map]
      exact congrArg Except.ok (Subtype.ext ((Except.ok.inj compared).trans original))
end Fit.Before
#print axioms NixFixup.allPrevious
#print axioms Fit.Before.priorFile
#print axioms Editor.SearchPath.shrinkAt1707
