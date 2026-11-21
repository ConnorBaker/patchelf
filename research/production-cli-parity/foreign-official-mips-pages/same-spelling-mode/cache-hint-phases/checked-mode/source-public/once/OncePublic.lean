import Once
import CacheWrite
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand
namespace CacheMode.Once
private theorem success {x : Except String α} {k : α → Except String β}
    (h : (x >>= k)=.ok b) : ∃ a, x=.ok a ∧ k a=.ok b := by
  cases x with
  | ok a => exact ⟨a,rfl,h⟩
  | error e => contradiction

/-- Same source-qualified value that reaches the logged file write, now also
    produced by the shared pure stages at this literal request. -/
theorem certified_choice (ok : certified src text dest force=.ok c) :
    once (request text dest force) (options dest force) src text 4096 false =
      .ok (emit src c.val) := by
  unfold certified at ok
  obtain ⟨p,_,ok⟩ := success ok
  obtain ⟨_,_,ok⟩ := success ok
  obtain ⟨_,_,ok⟩ := success ok
  obtain ⟨⟨hint⟩,_,ok⟩ := success ok
  cases ok
  rw [same]
  have arg : (request text dest force).pathValue "--set-rpath"=some text := by cases force <;> rfl
  have choice := cache_choice _ _ _ _ _ arg hint
  simp only [arg] at choice
  unfold late
  change (setClassPath src text force none 4096 false >>= _) = _
  rw [p.pure.actual]
  exact choice
end CacheMode.Once
#print axioms CacheMode.Once.certified_choice
