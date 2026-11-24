import Winner
open Editor Editor.Dynamic
open private Operand Operand.mk Operand.role Operand.width Operand.index Reference Reference.mk Reference.toOperand Reference.name
  Image Image.pool Image.operands Image.references Role.isPath readings from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Fit

private def refsIn (pool : ByteArray) (ops : List Operand) :=
  ops.mapM (m := Except String) fun op => return Reference.mk op (← StringPool.lookup pool (Operand.index op))

private def rewritten (path : ByteArray) (r : Reference) :=
  Reference.mk (Reference.toOperand r) ((setSearchPath false path) ((Operand.role (Reference.toOperand r)),Reference.name r)).2

/-- Name evidence is requested at the linked numeric operand's actual index. Reads after
    the first protected suffix may start anywhere, including on its old NUL. -/
def Covered (pre : ByteArray) (free : Nat) (op : Operand) : Prop :=
  if Role.isPath (Operand.role op) then
    Operand.role op = .dynamic 29 ∧ Operand.index op = pre.size
  else (∃ name, StringPool.lookup pre (Operand.index op) = .ok name) ∨ pre.size + free ≤ Operand.index op

/-- Successful ordered lookup is its original operand projection plus one name fact per occurrence. -/
private theorem graph (pool : ByteArray) (ops : List Operand) (rs : List Reference) :
    refsIn pool ops = .ok rs ↔ ops = rs.map Reference.toOperand ∧
      ∀ r ∈ rs, StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok (Reference.name r) := by
  induction ops generalizing rs with
  | nil => cases rs <;> simp [refsIn,pure,Except.pure]
  | cons o os ih =>
    simp only [refsIn,List.mapM_cons,bind_assoc,pure_bind]
    change (do let n ← StringPool.lookup pool (Operand.index o); let t ← refsIn pool os
               pure (Reference.mk o n :: t)) = _ ↔ _
    cases head : StringPool.lookup pool (Operand.index o) <;> cases tail : refsIn pool os <;>
      cases rs with
      | nil => simp [bind,Except.bind,pure,Except.pure]
      | cons r rs => cases r; simp_all [bind,Except.bind,pure,Except.pure,List.mem_cons] <;> grind

/-- Interpret the original-derived numeric operands using the pool proposed for this phase. -/
def localRoster (pool : ByteArray) (ops : List Operand) (want : Observations) :
    Option {rs : List Reference // refsIn pool ops = .ok rs ∧ readings rs = want} := do
  let ⟨rs,found⟩ ← (witness (refsIn pool ops)).toOption
  if h : readings rs = want then some ⟨rs,found,h⟩ else none

/-- Transport the complete role-indexed reference roster from an original terminated pool.
    Every hypothesis is about the original operands and strings or the requested edit. -/
theorem fittingRoster {ops : List Operand} {rs : List Reference}
    (pre old path post : ByteArray) (free : Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (original : refsIn (pre ++ old.push 0 ++ post) ops = .ok rs) :
    refsIn (pre ++ StringPool.fillPath old path free ++ post) ops = .ok (rs.map (rewritten path)) ∧
    readings (rs.map (rewritten path)) = (readings rs).map (setSearchPath false path) := by
  have ff := StringPool.fitting pre old path post free fits clean
  dsimp only at ff
  rw [StringPool.fillPath_copy] at ff
  obtain ⟨rfl,look⟩ := (graph ..).mp original
  constructor
  · apply (graph ..).mpr
    refine ⟨by simp [List.map_map,Function.comp_def,rewritten],?_⟩
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    let op := Reference.toOperand r
    have atOld := look r hr
    have cov := covered op (List.mem_map_of_mem hr)
    change StringPool.lookup _ (Operand.index op) = .ok ((setSearchPath false path) (Operand.role op,Reference.name r)).2
    unfold Covered at cov
    by_cases hp : Role.isPath (Operand.role op)
    · simp only [hp,ite_true] at cov
      simp only [setSearchPath,hp,ite_true,cov.2]
      exact StringPool.fillPath_reads _ _ _ _ _ fits clean
    · simp only [hp,Bool.false_eq_true,ite_false] at cov ⊢
      simp only [setSearchPath,hp,Bool.false_eq_true,ite_false]
      rcases cov with ⟨s,earlier⟩ | h
      · have eq := StringPool.retained _ post (StringPool.retained pre (old.push 0) earlier)
        exact (ff.2.1 _ _ earlier).trans (eq.symm.trans atOld)
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
        rw [hk] at atOld ⊢
        exact (ff.2.2 k).trans atOld
  · simp only [readings,List.map_map]
    apply List.map_congr_left
    intro r hr
    -- Every reference inherits its role from the operand list. In particular, RPATH
    -- cannot be present when the original source profile elects only RUNPATH.
    have cov := covered _ (List.mem_map_of_mem hr)
    unfold Covered at cov
    by_cases yes : Role.isPath (Operand.role (Reference.toOperand r))
    · simp only [yes,ite_true] at cov
      simp [Function.comp_def,rewritten,setSearchPath,yes,cov.1]
      rfl
    · simp [Function.comp_def,rewritten,setSearchPath,yes]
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
