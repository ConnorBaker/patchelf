import Winner
open Editor Editor.Dynamic
open private Operand Operand.mk Operand.role Operand.width Operand.index Reference Reference.mk Reference.toOperand Reference.name
  Image Image.pool Image.operands Image.references Role.isPath readings from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Fit

private def refsIn (pool : ByteArray) (ops : List Operand) :=
  ops.mapM (m := Except String) fun op => return Reference.mk op (← StringPool.lookup pool (Operand.index op))

private theorem refsCons (p : ByteArray) (a : Operand) (as : List Operand) :
    refsIn p (a :: as) = (do let n ← StringPool.lookup p (Operand.index a); let rs ← refsIn p as; pure (Reference.mk a n :: rs)) := by
  simp only [refsIn,List.mapM_cons,bind_assoc,pure_bind]

private def rewritten (path : ByteArray) (r : Reference) :=
  Reference.mk (Reference.toOperand r) ((setSearchPath false path) ((Operand.role (Reference.toOperand r)),Reference.name r)).2

/-- Name evidence is requested at the linked numeric operand's actual index. Reads after
    the first protected suffix may start anywhere, including on its old NUL. -/
def Covered (pre : ByteArray) (free : Nat) (op : Operand) : Prop :=
  if Role.isPath (Operand.role op) then
    Operand.role op = .dynamic 29 ∧ Operand.index op = pre.size
  else (∃ name, StringPool.lookup pre (Operand.index op) = .ok name) ∨ pre.size + free ≤ Operand.index op

private theorem mapReferences (before after : ByteArray) (path : ByteArray) (ops : List Operand)
    (names : ∀ op ∈ ops, ∀ n, StringPool.lookup before (Operand.index op) = .ok n →
      StringPool.lookup after (Operand.index op) = .ok ((setSearchPath false path) (Operand.role op,n)).2)
    (old : refsIn before ops = .ok rs) : refsIn after ops = .ok (rs.map (rewritten path)) := by
  induction ops generalizing rs with
  | nil => cases old; rfl
  | cons op ops ih =>
    rw [refsCons] at old ⊢
    cases h : StringPool.lookup before (Operand.index op) with
    | error => simp [h,bind,Except.bind] at old
    | ok n =>
      have ns := names op List.mem_cons_self n h
      cases tail : refsIn before ops with
      | error => simp [h,tail,bind,Except.bind,pure,Except.pure] at old
      | ok more =>
        have rest := ih (fun a ha => names a (List.mem_cons_of_mem op ha)) tail
        simp [h,tail,bind,Except.bind,pure,Except.pure] at old
        cases old
        simp [ns,rest,bind,Except.bind,pure,Except.pure,rewritten]

private theorem origins (pool : ByteArray) (ops : List Operand) (read : refsIn pool ops = .ok rs) :
    rs.map Reference.toOperand = ops := by
  induction ops generalizing rs with
  | nil => cases read; rfl
  | cons op ops ih =>
    rw [refsCons] at read
    cases h : StringPool.lookup pool (Operand.index op) <;> cases tail : refsIn pool ops <;>
      simp [h,tail,bind,Except.bind,pure,Except.pure] at read
    cases read
    simp [ih tail]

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
  constructor
  · apply mapReferences _ _ _ _ _ original
    intro op member n atOld
    have cov := covered op member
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
    have mem : Reference.toOperand r ∈ ops := origins _ _ original ▸ List.mem_map_of_mem hr
    have cov := covered _ mem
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
