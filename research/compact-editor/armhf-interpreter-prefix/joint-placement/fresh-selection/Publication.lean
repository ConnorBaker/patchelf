import Fresh
import Winner
namespace WindowFile
open Editor Header Interpreter

theorem Offered.publication {src path page} (g : Offered src path page) :
    ∃ out, Interpreter.set src path page = .ok out ∧ Interpreter.Reads out path := by
  have succeeds : ∃ b, resize src path g.s g.ps g.p page = .ok b := by
    simp only [resize,g.resources,bind,Except.bind]
    apply choose_has
    exact ⟨_,fresh_eq g.plan g.reads⟩
  obtain ⟨b,done_⟩ := succeeds
  exact ⟨b.val,by simp [Interpreter.set,g.selected,g.programs,g.first,g.width,done_,bind,Except.bind,pure,Except.pure],
    b.property⟩
end WindowFile
