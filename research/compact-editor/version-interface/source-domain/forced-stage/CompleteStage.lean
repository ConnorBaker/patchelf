import ForceStage
open Editor Header Dynamic
open private Image Image.ps Image.pool Image.strtab Image.references Reference readings
  image keepDynamicObjects windows require assign place from Editor.Dynamic
namespace FitPath
theorem Stage.complete (s : Stage src req) {fresh again} (page : Option Nat)
    (geom : image (emit src s.writes) = .ok fresh)
    (objects : keepDynamicObjects s.v fresh src (emit src s.writes) = .ok ())
    (numbers : Image.references fresh (emit src s.writes) = .ok again)
    (names : readings again = (readings s.rs).map req)
    (window : (windows s.v fresh (emit src s.writes) s.clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true) :
    edit src req page = .ok (emit src s.writes) := by
  have yes (msg : String) : require true msg = .ok () := rfl
  have stay : place s.v src (emit (Image.pool s.v) s.clean) page (some s.support) false = .ok [] := by
    simp only [place,s.size,beq_self_eq_true,ite_true]; rfl
  set_option linter.unusedSimpArgs false in
    simp only [edit,realize,witness_ok s.input,bind,Except.bind,witness_ok s.references,s.program,Bool.true_or,yes,
      witness_ok s.reads,witness_ok s.retired,s.indexes,s.uncached,Bool.not_false,Bool.or_true,s.permitted,stay,
      List.append_nil,Bool.false_and,Bool.false_eq_true,ite_false]
  let ws := s.writes ++ []
  have ge : image (emit src ws) = .ok fresh := by simpa [ws] using geom
  have rf : Image.references fresh (emit src ws) = .ok again := by simpa [ws] using numbers
  dsimp only [ws,Stage.writes] at ge rf
  dsimp only [Stage.writes] at objects window
  set_option linter.unusedSimpArgs false in
    simp only [witness_ok ge,objects,bind,Except.bind,witness_ok rf,names,window,eq_self,and_self,dite_true]
  rfl
end FitPath
