import FileReading
open Editor Header Dynamic
open private Image Image.ps Image.pool Image.strtab Image.references Image.editReads Reference readings
  image keepDynamicObjects windows require hasProgram assign retainIndices pathRetirement place expected held from Editor.Dynamic
namespace Fit
/-- Interpret the source's ordered name assignments, retired string bytes and elected placement
    as the ordinary edit. Reused with a private slot, a resident spelling and pool growth. -/
theorem fromAssignment {src req page indices moves fresh again ws} (a : NameAssignment src req false)
    (program : hasProgram (Image.ps a.v) = true)
    (unmarked : cacheMarker src = false) (permitted : retainIndices src a.pool a.support.2 a.rs req false a.tags = .ok indices)
    (placed : place a.v src a.pool page (some a.support) false = .ok moves)
    (ordered : indices ++ a.clean.map (fun (i,b) => ((Image.strtab a.v).file.pos+i,b)) ++ moves = ws)
    (geom : image (emit src ws) = .ok fresh) (objects : keepDynamicObjects a.v fresh src (emit src ws) = .ok ())
    (reference : Image.references fresh (emit src ws) = .ok again) (names : readings again = (readings a.rs).map req)
    (store : (windows a.v fresh (emit src ws) a.clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true)
    (fixed : (!a.clean.isEmpty && !moves.isEmpty) = false ∨
      (expected a.v fresh src (emit src ws) a.rs req a.support.2 a.clean).all (fun pair => held (emit src ws) pair.1)) :
    edit src req page = .ok (emit src ws) := by
  obtain ⟨v,rs,support,clean,pool,tags,hi,hr,hs,hc,hq⟩ := a
  have yes (msg : String) : require true msg = .ok () := rfl
  have picked : nameAssignment src req false = .ok ⟨v,rs,support,clean,pool,tags,hi,hr,hs,hc,hq⟩ := by
    simp only [nameAssignment,witness_ok hi,bind,Except.bind,witness_ok hr,program,Bool.true_or,yes,
      witness_ok hs,witness_ok hc,witness_ok hq,pure,Except.pure]
  subst ws
  rcases fixed with fixed | stable
  set_option linter.unusedSimpArgs false in
  all_goals
    simp only [edit,realize,picked,bind,Except.bind,unmarked,Bool.not_false,Bool.or_true,yes,permitted,
      Bool.false_and,placed,witness_ok geom,Bool.false_eq_true,ite_false,objects,witness_ok reference,names,
      eq_self,store,and_self,dite_true]
  · simp [fixed]; rfl
  · split <;> try rfl
    split <;> try rfl
    rename_i h
    simp only [h,Option.all] at stable
    split <;> first | rfl | contradiction
end Fit
