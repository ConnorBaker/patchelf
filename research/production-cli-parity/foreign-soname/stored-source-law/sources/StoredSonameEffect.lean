import SonameRows
namespace Patchelf.Research.StoredSoname
open Patchelf.Elf ClassView StoredNeeded

private local instance : ReflBEq ByteArray where rfl := by rintro ⟨xs⟩; change (xs == xs) = true; simp

/-- The branch condition is about the original roles. Every read of the returned bytes
used here has separately been derived from the finite source assignments. -/
theorem set_stored {v src text} (page : Nat) (keep : Bool)
    (source : view src = .ok v) (dso : v.objType = 3)
    (visible : (StringTable.mk (text.push 0)).lookup 0 = some text)
    (p : Plan v src text) (r : Soname.RoleReadback v src p.words text)
    (edit : r.before.all (fun row => sonameMeaning row == some text) = false)
    (retain : retainRuntimeRelocations src (emit src p.words) = .ok ()) :
    setClassSoname src text page keep = .ok (emit src p.words) ∧
      (do let dst ← setClassSoname src text page keep
          let u ← view dst
          u.stringRoles dst) = .ok (r.before.map (sonameRequest · text)) := by
  have run : setClassSoname src text page keep = .ok (emit src p.words) := by
    have isEmpty : ByteArray.empty.isEmpty = true := rfl
    simp [setClassSoname,source,dso,visible,r.source,edit,isEmpty,stored p,r.targetView,r.target,
      retain,need,bind,Except.bind,pure,Except.pure]
  exact ⟨run,by rw [run]; simp [r.targetView,r.target,bind,Except.bind]⟩

end Patchelf.Research.StoredSoname
