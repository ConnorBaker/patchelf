import FileReading
open Editor Header Dynamic
open private Image Image.strtab Image.references image keepDynamicObjects windows require retainIndices place readings expected held from Editor.Dynamic
namespace Fit.Choice
def alternate {src req} (a : NameAssignment src req false) (moves : Writes) (fresh : Image) (mid : ByteArray) :
    Option Writes := do
  guard (!a.clean.isEmpty && !moves.isEmpty)
  let (pending,_) ← expected a.v fresh src mid a.rs req a.support.2 a.clean
  guard (!held mid pending)
  return pending

theorem chosen {src req page ix move fresh again ws} (a : NameAssignment src req false)
    (uncached : cacheMarker src = false)
    (indices : retainIndices src a.pool a.support.2 a.rs req false a.tags = .ok ix)
    (placed : place a.v src a.pool page (some a.support) false = .ok move)
    (ordered : ix ++ a.clean.map (fun (i,b) => ((Image.strtab a.v).file.pos+i,b)) ++ move = ws)
    (geom : image (emit src ws) = .ok fresh)
    (objects : keepDynamicObjects a.v fresh src (emit src ws) = .ok ())
    (refs : Image.references fresh (emit src ws) = .ok again)
    (names : readings again = (readings a.rs).map req)
    (stored : (windows a.v fresh (emit src ws) a.clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true)
    (picked : nameAssignment src req false = .ok a) :
    ∃ out, edit src req page = .ok out ∧ (out = emit src ws ∨ ∃ x,
      alternate a move fresh (emit src ws) = some x ∧
      out = emit (emit src ws) x) := by
  obtain ⟨v,rs,support,clean,pool,tags,hi,hr,hs,hc,hq⟩ := a
  subst ws
  have yes (msg : String) : require true msg = .ok () := rfl
  simp only [edit,realize,picked,bind,Except.bind,uncached,Bool.not_false,Bool.or_true,yes,indices,
    Bool.false_and,placed,witness_ok geom,Bool.false_eq_true,ite_false,objects,witness_ok refs,names,
    eq_self,stored,and_self,dite_true]
  repeat' split
  all_goals first | exact ⟨_,rfl,.inl rfl⟩ | refine ⟨_,rfl,.inr ⟨_,?_,rfl⟩⟩
  simp_all [alternate,guard,Bind.bind,Option.bind,Pure.pure]

end Fit.Choice
