import Patchelf.CLI.PathOccurrences
open Patchelf Elf ClassView CLI
namespace OriginalSelection

/-- When the originally elected secondary RPATH already has the requested spelling,
    the requested meaning is independent of the successful suffix-sharing decision. -/
theorem electedSecondary
    (src raw old : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (i j index tag : Nat) (sharing : Bool)
    (roles : ShrinkPath.occurrences r.strings.zipIdx (·.1.1) Prod.snd true = (some i, some j))
    (first : r.strings[i]? = some (29,some old))
    (second : r.strings[j]? = some (15,some (InterpSection.visible raw)))
    (apart : i ≠ j) (cell : (r.rows.filter (fun row => pathStringTag row.1))[i]? = some (tag,index))
    (hit : PathOccurrences.shared src v r linked (index+old.size) = .ok sharing) :
    PathOccurrences.roleGoal src v r linked raw false =
      .ok (r.strings.set! i (29,some (InterpSection.visible raw))) := by
  obtain ⟨hj,hval⟩ := Array.getElem?_eq_some_iff.mp second
  have keep : (r.strings.set! i (29,some (InterpSection.visible raw))).set! j
      (15,some (InterpSection.visible raw)) = r.strings.set! i (29,some (InterpSection.visible raw)) := by
    simp only [Array.set!_eq_setIfInBounds]
    have hj' : j < (r.strings.setIfInBounds i (29,some (InterpSection.visible raw))).size := by simpa using hj
    rw [Array.setIfInBounds, dif_pos hj', ← hval]
    simpa only [Array.getElem_setIfInBounds_ne hj apart] using Array.set_getElem_self (xs := r.strings.setIfInBounds i (29,some (InterpSection.visible raw))) hj'
  simp only [Array.set!_eq_setIfInBounds] at keep
  simp [PathOccurrences.roleGoal,roles,first,cell,hit,keep,Bind.bind,Except.bind,Pure.pure,Except.pure]
end OriginalSelection
#print axioms OriginalSelection.electedSecondary
