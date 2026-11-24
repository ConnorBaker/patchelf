import PathConstruction
open Editor Header Dynamic FileReading
open private Image Image.strtab Image.pool Image.references Image.editReads Image.dynamicObjects Image.atPool image observedAt
  Reference Reference.name Reference.toOperand Operand.role Operand.index Operand.width Role.isPath
  pathRetirement retire place readings windows keepDynamicObjects require from Editor.Dynamic

namespace PathSource
deriving instance ReflBEq for Role

/-- The source certificate produced by fitting supplies all final readings. The other premises
    describe one original RUNPATH, the actual assignment of its source slot and live finite index. -/
theorem fixed {src target : ByteArray} (s : FitPath.Stage src (setSearchPath false target))
    (r : Reference) (one : s.rs.filter (fun x => Role.isPath (Operand.role (Reference.toOperand x))) = [r])
    (kind : Operand.role (Reference.toOperand r) = .dynamic 29)
    (clean : 0 ∉ target.data) (tags : s.tags = [])
    (slot : StringPool.lookup (emit (Image.pool s.v) s.clean) (Operand.index (Reference.toOperand r)) = .ok target)
    (width : Operand.index (Reference.toOperand r) < 256 ^ Operand.width (Reference.toOperand r))
    (mapped : Realizes src (emit src s.writes) (setSearchPath false target))
    (storage : StoredPaths src (emit src s.writes) (setSearchPath false target))
    (objects : FitPath.KeptObjects src (emit src s.writes)) :
    ∀ page, assignPath src target false page = .ok (emit src s.writes) := by
  intro page
  let out := emit src s.writes
  let req := setSearchPath false target
  obtain ⟨old,ho,hn⟩ := mapped
  have oi := observedAt s.input s.references
  have keyof : old = readings s.rs := Except.ok.inj (ho.symm.trans oi)
  subst old
  rcases fi : image out with err | fresh
  · unfold observe at hn
    change (do return readings (← Image.references (← image out) out)) = _ at hn
    simp [fi,bind,Except.bind] at hn
  rcases fr : Image.references fresh out with err | rs
  · change (do return readings (← Image.references (← image out) out)) = _ at hn
    simp [fi,fr,bind,Except.bind] at hn
  have wanted : readings rs = (readings s.rs).map req :=
    Except.ok.inj ((observedAt fi fr).symm.trans hn)
  have retired : retire s.v src s.support.2 s.rs req = s.clean := by
    have h := s.retired
    simpa only [pathRetirement,Bool.not_false,ite_true,pure,Except.pure,Except.ok.injEq] using h
  obtain ⟨obs,old,new⟩ := objects
  have before : Image.dynamicObjects s.v src = .ok obs := by simpa [s.input,Except.bind] using old
  have after : Image.dynamicObjects fresh out = .ok obs := by
    change (image out).bind _ = _ at new
    simpa [fi,Except.bind] using new
  have kept : keepDynamicObjects s.v fresh src out = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp [before,after,bind,Except.bind,require,pure,Except.pure]
  obtain ⟨ws,hw,safe⟩ := storage
  change pathWindows src out req false = .ok ws at hw
  have wh : windows s.v fresh out s.clean = ws := by
    simpa only [pathWindows,s.input,s.references,s.reads,s.retired,fi,bind,Except.bind,pure,Except.pure,
      Except.ok.injEq, req] using hw
  have ok : (windows s.v fresh out s.clean).all (fun w => w.1 == w.2.1 && w.1 == w.2.2) := by
    rw [wh]
    exact List.all_eq_true.mpr fun x hx => by simp [(safe x hx).1,(safe x hx).2]
  have room : place s.v src (emit (Image.pool s.v) s.clean) page (some s.support) false = .ok [] := by
    simp [place,s.size,pure,Except.pure]
  have write : emit src (Image.atPool s.v s.clean) = out := by
    simp [out,FitPath.Stage.writes,tags,Image.atPool]
  have allowed : preserves src s.support.2 [] = true := by simpa [tags] using s.permitted
  dsimp only [req] at retired wanted
  simp only [assignPath,s.input,s.references,one,dite_eq_left clean,bind,Except.bind,s.reads]
  rw [retired, StringPool.internAt_of_read clean slot]
  have sameTag : (Role.dynamic 29 != Role.dynamic 29) = false := rfl
  simp [sameTag,kind,width,allowed,room,write,fi,kept,fr,wanted,ok,require,pure,Except.pure]
  rfl
end PathSource
