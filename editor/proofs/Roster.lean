import Winner
import Batteries.Data.Except
import Batteries.Data.List.Lemmas
open Editor Editor.Dynamic
open private Operand Operand.mk Operand.role Operand.width Operand.index Reference Reference.mk Reference.toOperand Reference.name
  Image Image.pool Image.operands Image.references Role.isPath readings from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Fit

private def refsIn (pool : ByteArray) (ops : List Operand) :=
  ops.mapM (m := Except String) fun op => Reference.mk op <$> StringPool.lookup pool (Operand.index op)

private def rewritten (path : ByteArray) (r : Reference) :=
  Reference.mk (Reference.toOperand r) ((setSearchPath false path) ((Operand.role (Reference.toOperand r)),Reference.name r)).2

/-- Name evidence is requested at the linked numeric operand's actual index. Reads after
    the first protected suffix may start anywhere, including on its old NUL. -/
def Covered (pre : ByteArray) (free : Nat) (op : Operand) : Prop :=
  if Role.isPath (Operand.role op) then
    Operand.role op = .dynamic 29 ∧ Operand.index op = pre.size
  else (∃ name, StringPool.lookup pre (Operand.index op) = .ok name) ∨ pre.size + free ≤ Operand.index op

/-- Transport the complete role-indexed reference roster from an original terminated pool.
    Every hypothesis is about the original operands and strings or the requested edit. -/
theorem fittingRoster {ops : List Operand} {rs : List Reference}
    (pre old path post : ByteArray) (free : Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (original : refsIn (pre ++ old.push 0 ++ post) ops = .ok rs) :
    refsIn (pre ++ StringPool.fillPath old path free ++ post) ops = .ok (rs.map (rewritten path)) ∧
    readings (rs.map (rewritten path)) = (readings rs).map (setSearchPath false path) := by
  have frame := StringPool.fitting pre old path post free fits clean
  dsimp only at frame
  rw [StringPool.fillPath_copy] at frame
  rw [refsIn,List.mapM_eq_ok_iff_forall₂] at original ⊢
  induction original with
  | nil => exact ⟨.nil,rfl⟩
  | @cons op r ops rs named _ ih =>
    obtain ⟨name,look,rfl⟩ := Except.map_eq_ok.mp named
    obtain ⟨rest,names⟩ := ih (fun x membership => covered x (.tail _ membership))
    let request := setSearchPath false path (Operand.role op,name)
    have source := covered op List.mem_cons_self
    have one : StringPool.lookup (pre ++ StringPool.fillPath old path free ++ post) (Operand.index op) = .ok request.2 ∧
        Operand.role op = request.1 := by
      by_cases isPath : Role.isPath (Operand.role op)
      · simp only [Covered,isPath,ite_true] at source
        exact ⟨by simpa [request,setSearchPath,isPath,source.2] using StringPool.fillPath_reads pre old path post free fits clean,
          by simpa [request,setSearchPath,isPath] using source.1⟩
      · simp only [Covered,isPath,Bool.false_eq_true,ite_false] at source
        simp only [request,setSearchPath,isPath,Bool.false_eq_true,ite_false,eq_self,and_true]
        rcases source with ⟨s,early⟩ | later
        · exact (frame.2.1 _ _ early).trans ((StringPool.retained _ post (StringPool.retained _ _ early)).symm.trans look)
        · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le later
          exact hk ▸ (frame.2.2 k).trans (hk ▸ look)
    refine ⟨.cons (Except.map_eq_ok.mpr ⟨request.2,one.1,rfl⟩) rest,?_⟩
    change (Operand.role op,request.2) :: readings (rs.map (rewritten path)) = request :: (readings rs).map (setSearchPath false path)
    rw [names,one.2]
theorem roster {v fresh : Image} {src out : ByteArray} {ops : List Operand} {rs : List Reference}
    (pre old path post : ByteArray) (free : Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (prior : Image.pool v = pre ++ old.push 0 ++ post)
    (pool : Image.pool fresh = pre ++ StringPool.fillPath old path free ++ post)
    (operands : Image.operands v src = .ok ops) (same : Image.operands fresh out = .ok ops)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (original : Image.references v src = .ok rs) :
    Image.references fresh out = .ok (rs.map (rewritten path)) ∧
    readings (rs.map (rewritten path)) = (readings rs).map (setSearchPath false path) := by
  change (do refsIn (Image.pool v) (← Image.operands v src)) = _ at original
  change (do refsIn (Image.pool fresh) (← Image.operands fresh out)) = _ ∧ _
  simp only [operands,same,bind,Except.bind,prior,pool] at original ⊢
  exact fittingRoster pre old path post free fits clean covered original
end Fit
