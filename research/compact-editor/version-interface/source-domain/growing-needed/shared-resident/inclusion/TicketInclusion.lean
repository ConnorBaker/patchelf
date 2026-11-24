import WheelStage
import OperandInclusion
import ElectionInclusion
open Editor Header Dynamic Acquisition FileReading
open private Image Image.ps Image.pool Image.objectValues Image.references Image.editReads Image.dynamicObjects Image.operands image Reference Reference.toOperand hasProgram pathRetirement assign place from Editor.Dynamic
open private idx role spelling from Resident
open private held from WheelOperands
namespace Wheel

theorem ticketResident {src old new : ByteArray} {v fresh : Image} {rs : List Reference} {rep : Reference} {ws : Writes} {support}
    (hv : image src = .ok v) (hr : Image.references v src = .ok rs) (program : hasProgram (Image.ps v))
    (repFound : rs.find? (fun r => (replaceNeeded [(old,new)] (role r,spelling r)).2 != spelling r) = some rep)
    (clean : 0 ∉ new.data)
    (roles : ∀ r ∈ rs, (replaceNeeded [(old,new)] (role r,spelling r)).1 = role r)
    (changed : ∀ r ∈ rs, (replaceNeeded [(old,new)] (role r,spelling r)).2 ≠ spelling r →
      (replaceNeeded [(old,new)] (role r,spelling r)).2 = new)
    (picked : assign (format src) (Image.pool v) rs (replaceNeeded [(old,new)]) false = .ok (Image.pool v,ws))
    (chosen : (StringPool.internAt (Image.pool v) (idx rep) new clean).bytes = Image.pool v)
    (orig : Image.editReads v src rs (replaceNeeded [(old,new)]) = .ok support)
    (ret : pathRetirement v src support.2 rs (replaceNeeded [(old,new)]) false = .ok [])
    (absent : cacheMarker src = false) (permit : preserves src support.2 ws)
    (geom : image (emit src ws) = .ok fresh) (predicts : (predicted src ws).isSome)
    (pool : Image.pool fresh = Image.pool v) (numeric : (operands src ws fresh).isSome)
    (numbers : Image.operands fresh (emit src ws) = .ok
      ((rs.map (requested (replaceNeeded [(old,new)]) (StringPool.internAt (Image.pool v) (idx rep) new clean).index)).map Reference.toOperand))
    (objects : Image.dynamicObjects v src = .ok os) (obj : Image.objectValues fresh = Image.objectValues v)
    (safe : Fit.Local.permits (Image.objectValues v).run src ws) :
    ∃ winner, ticket src old new = some winner ∧ winner.val = (true,ws) := by
  have aq {α : Type} {e : Except String α} {x} (h : e = .ok x) : acquire e = some ⟨x,h⟩ := by
    simp [acquire,witness_ok h,Except.toOption]
  have vf (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
  have placed : place v src (Image.pool v) none (some support) false = .ok [] := by simp [place]; rfl
  obtain ⟨⟨f,hf⟩,pf⟩ := Option.isSome_iff_exists.mp predicts
  cases Except.ok.inj (hf.symm.trans geom)
  obtain ⟨⟨o,ho⟩,po⟩ := Option.isSome_iff_exists.mp numeric
  cases Except.ok.inj (ho.symm.trans numbers)
  have heldSome : (held src ws (Image.objectValues fresh)).isSome := by
    change eval src (Image.objectValues v) = .ok os at objects
    rw [obj]
    simp [held,witness_ok objects,Except.toOption,bind,Option.bind,vf _ safe,pure]
  obtain ⟨⟨a,ha,ha'⟩,pa⟩ := Option.isSome_iff_exists.mp heldSome
  rw [obj] at ha
  cases Except.ok.inj (ha.symm.trans objects)
  let full := ws ++ ([] : Writes)
  have same : full = ws := List.append_nil ws
  have pf' : ∃ k, predicted src full = some k ∧ k.val = fresh := by rw [same]; exact ⟨_,pf,rfl⟩
  have po' : ∃ k, operands src full fresh = some k ∧ k.val = (rs.map (requested (replaceNeeded [(old,new)]) (StringPool.internAt (Image.pool v) (idx rep) new clean).index)).map Reference.toOperand := by rw [same]; exact ⟨_,po,rfl⟩
  have pa' : ∃ k, held src full (Image.objectValues fresh) = some k ∧ k.val = os := by rw [same]; exact ⟨_,pa,rfl⟩
  obtain ⟨⟨_,_⟩,pf',rfl⟩ := pf'; obtain ⟨⟨_,_⟩,po',eqOps⟩ := po'; obtain ⟨⟨_,_⟩,pa',rfl⟩ := pa'
  delta ticket
  rw [aq hv]; dsimp only [bind,Option.bind]
  rw [aq hr]; dsimp only
  rw [vf _ program]; dsimp only
  rw [repFound]; dsimp only
  rw [vf _ clean]; dsimp only
  rw [vf _ roles]; dsimp only
  rw [vf _ changed]; dsimp only
  rw [aq orig]; dsimp only
  rw [aq ret]; dsimp only
  rw [vf _ (Eq.refl ([] : Writes))]; dsimp only
  rw [aq picked]; dsimp only
  rw [vf _ chosen.symm]; dsimp only
  rw [vf _ absent]; dsimp only
  rw [vf _ permit]; dsimp only
  rw [aq placed]; dsimp only
  rw [pf']; dsimp only
  rw [vf _ pool]; dsimp only
  rw [po']; dsimp only
  simp only [verified,dite_eq_left eqOps]
  rw [aq objects]; dsimp only
  rw [pa']; dsimp only
  simp only; exact ⟨_,rfl,by simp⟩
end Wheel
