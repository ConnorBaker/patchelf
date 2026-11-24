import FileRealization
open Editor Header Dynamic
open private Image Image.ps Image.pool Image.strtab Image.references Image.editReads Reference readings
  image keepDynamicObjects windows require hasProgram assign pathRetirement place from Editor.Dynamic
open private detached finalViews from Editor.Dynamic
namespace Released
/-- Interpret the source's ordered name assignments, retired string bytes and elected placement
    as the ordinary edit. Reused with a private slot, a resident spelling and pool growth. -/
theorem admitted {src req page v rs support clean pool indices moves fresh again ws}
    (input : image src = .ok v) (refs : Image.references v src = .ok rs) (program : hasProgram (Image.ps v) = true)
    (reads : Image.editReads v src rs req = .ok support) (retire : pathRetirement v src support.2 rs req false = .ok clean)
    (chosen : assign (format src) (emit (Image.pool v) clean) rs req false = .ok (pool,indices))
    (unmarked : cacheMarker src = false) (permitted : preserves src support.2 indices = true)
    (placed : place v src pool page (some support) false = .ok moves)
    (ordered : indices ++ clean.map (fun (i,b) => ((Image.strtab v).file.pos+i,b)) ++ moves = ws)
    (geom : image (emit src ws) = .ok fresh) (objects : keepDynamicObjects v fresh src (emit src ws) = .ok ())
    (reference : Image.references fresh (emit src ws) = .ok again) (names : readings again = (readings rs).map req)
    (store : (windows v fresh (emit src ws) clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true) :
    ∃ out, edit src req page = .ok out ∧ (out = emit src ws ∨
      ∃ trim, detached v fresh src (emit src ws) rs req support.2 = some trim ∧
        out = emit (emit src ws) (trim.map fun (i,b) => ((Image.strtab v).file.pos+i,b))) := by
  have yes (msg : String) : require true msg = .ok () := rfl
  simp only [edit, realize, bind, Except.bind, witness_ok input, witness_ok refs, program, Bool.true_or, yes,
    witness_ok reads, witness_ok retire, chosen, unmarked, Bool.not_false, Bool.or_true, permitted, Bool.false_and,
    placed, Bool.false_eq_true, ordered, dite_true, ite_false]
  let rest := indices ++ clean.map (fun (i,b) => ((Image.strtab v).file.pos+i,b)) ++ moves
  have ge : image (emit src rest) = .ok fresh := (show rest = ws from ordered).symm ▸ geom
  have rf : Image.references fresh (emit src rest) = .ok again := (show rest = ws from ordered).symm ▸ reference
  dsimp only [rest] at ge rf
  simp only [witness_ok ge,objects,witness_ok rf,names,store,eq_self,and_self,dite_true]
  repeat' split
  all_goals first | exact ⟨_,rfl,.inl rfl⟩ | exact ⟨_,rfl,.inr ⟨_,by assumption,rfl⟩⟩
end Released
#print axioms Released.admitted
