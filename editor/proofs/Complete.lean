import Roster
import Public
open Editor Editor.Dynamic
open private Image Image.ps Image.pool Image.strtab Image.dynamicObjects Image.editReads Image.references Image.operands
  Reference Reference.toOperand Operand Operand.role Operand.index Operand.width Role.isPath readings
  image hasProgram pathRetirement require assign place keepDynamicObjects windows from Editor.Dynamic
open private refsIn graph rewritten from Roster
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace Fit

private theorem installed (b raw : ByteArray) (pos : Nat) (within : pos ≤ b.size) :
    (Header.Area.mk pos raw.size).bytes (Header.emit b [(pos,raw)]) = raw := by
  change (raw.copySlice 0 b pos raw.size).extract pos (pos+raw.size) = _
  rw [ByteArray.copySlice_eq_append]
  simp only [Nat.zero_add,ByteArray.extract_zero_size]
  have len : (b.extract 0 pos).size = pos := by simp [ByteArray.size_extract,within]
  have slice (a x t : ByteArray) : (a ++ x ++ t).extract a.size (a.size+x.size) = x := by
    rw [← ByteArray.size_append,ByteArray.extract_append_size_left]
    exact ByteArray.extract_append_eq_right rfl (by simp)
  simpa only [len,ByteArray.size_data] using slice (b.extract 0 pos) raw (b.extract (pos + min raw.size (raw.size - 0)) b.size)

/-- Exact ordinary success for one fitting write given geometric and numeric-reader transport.
    All actual resulting name, storage, interning and placement checks follow. -/
theorem complete {src : ByteArray} {v fresh : Image} {ops : List Operand} {rs : List Reference} {support}
    (pre old path post : ByteArray) (free : Nat) (pg : Option Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (prior : Image.pool v = pre ++ old.push 0 ++ post)
    (imageSrc : image src = .ok v) (program : hasProgram (Image.ps v) = true) (cache : cacheMarker src = false)
    (numeric : Image.operands v src = .ok ops) (original : Image.references v src = .ok rs)
    (sourceReads : Image.editReads v src rs (setSearchPath false path) = .ok support)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (width : ∀ op ∈ ops, Role.isPath (Operand.role op) = true → pre.size < 256^Operand.width op) :
    let raw := StringPool.fillPath old path free
    let pos := (Image.strtab v).file.pos + pre.size
    let out := Header.emit src [(pos,raw)]
    pathRetirement v src support.2 rs (setSearchPath false path) false = .ok [(pre.size,raw)] →
    pos ≤ src.size →
    image out = .ok fresh → (Image.strtab fresh).file.pos = (Image.strtab v).file.pos →
    Image.pool fresh = pre ++ raw ++ post → Image.operands fresh out = .ok ops →
    (∃ objects, Image.dynamicObjects v src = .ok objects ∧ Image.dynamicObjects fresh out = .ok objects) →
    edit src (setSearchPath false path) pg = .ok out ∧
    (pg = none → old ≠ path → 0 ∉ old.data → FileEffect src out path old) := by
  intro raw pos out retire room reopened samePos freshPool transport objects
  have named := roster pre old path post free fits clean prior freshPool numeric transport covered original
  have orig : refsIn (Image.pool v) ops = .ok rs := by
    change (do refsIn (Image.pool v) (← Image.operands v src)) = _ at original
    simpa only [numeric,bind,Except.bind] using original
  let w := [(pre.size,raw)]
  have p : Header.emit (Image.pool v) w = pre ++ raw ++ post := by
    rw [prior]; exact StringPool.fillPath_copy pre old path post free
  have changedPoolSize : (Header.emit (Image.pool v) w).size = (Image.pool v).size := by rw [p,prior]; simp [raw]
  have asgn := assignSame (Header.emit (Image.pool v) w) (Header.format src) rs path false clean (by
    intro r hr yes
    have mem : Reference.toOperand r ∈ ops := ((graph ..).mp orig).1 ▸ List.mem_map_of_mem hr
    have h := covered _ mem
    simp only [Covered,yes,ite_true] at h
    rw [p,h.2]; exact ⟨h.1,StringPool.fillPath_reads _ _ _ _ _ fits clean,width _ mem yes⟩)
  have placement : place v src (Header.emit (Image.pool v) w) pg (some support) false = .ok [] := by
    simp only [place,changedPoolSize,beq_self_eq_true,ite_true]; rfl
  have keeps : keepDynamicObjects v fresh src out = .ok () := by
    obtain ⟨obj,a,b⟩ := objects
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [a,b,bind,Except.bind,beq_self_eq_true]; rfl
  have window : (Header.Area.mk pos raw.size).bytes out = raw := installed src raw pos room
  have win : (windows v fresh out w).all (fun x => decide (x.2.1 = x.1 ∧ x.2.2 = x.1)) = true := by
    change decide (((Header.Area.mk pos raw.size).bytes out = raw) ∧ (_ = raw)) && true = true
    simp only [samePos]
    change decide ((Header.Area.mk pos raw.size).bytes out = raw ∧ (Header.Area.mk pos raw.size).bytes out = raw) && true = true
    rw [window]; simp
  have yes (msg : String) : require true msg = .ok () := rfl
  have preserve : Header.preserves src support.2 [] = true := by simp [Header.preserves]
  dsimp only [out,pos,w] at reopened keeps win named placement asgn ⊢
  have edited : edit src (setSearchPath false path) pg = .ok out := by
    simp only [edit,realize,witness_ok imageSrc,bind,Except.bind,witness_ok original,program,Bool.true_or,yes,
      witness_ok sourceReads,witness_ok retire,asgn,cache,Bool.not_false,Bool.or_true,preserve,
      placement,List.nil_append,List.map_cons,List.map_nil,List.append_nil,Bool.false_and,Bool.false_eq_true,
      ite_false,witness_ok reopened,keeps,witness_ok named.1,named.2,win,true_and,eq_self,dite_true]
    have fEq : image (Header.emit src (List.map (fun x : Nat × ByteArray => ((Image.strtab v).file.pos+x.1,x.2)) [(pre.size,raw)] ++ [])) = .ok fresh := reopened
    have nEq : Image.references fresh (Header.emit src (List.map (fun x : Nat × ByteArray => ((Image.strtab v).file.pos+x.1,x.2)) [(pre.size,raw)] ++ [])) = .ok (rs.map (rewritten path)) := named.1
    simp only [witness_ok fEq,bind,Except.bind,keeps,witness_ok nEq,named.2,win,and_self,eq_self,dite_true]
    rfl
  refine ⟨edited,?_⟩
  intro page different oldClean file text provider w env wr plain literal spelling head names printed quiet read
  subst pg
  have changed : out ≠ src := by
    intro eq
    have atOut : image out = .ok fresh := reopened
    rw [eq] at atOut
    have images : fresh = v := Except.ok.inj (atOut.symm.trans imageSrc)
    have readOld := StringPool.retained _ post (StringPool.allocated pre old oldClean)
    have readNew := StringPool.fillPath_reads pre old path post free fits clean
    have both : pre ++ old.push 0 ++ post = pre ++ raw ++ post := prior.symm.trans (images ▸ freshPool)
    change StringPool.lookup (pre ++ raw ++ post) pre.size = .ok path at readNew
    rw [← both] at readNew
    exact different (Except.ok.inj (readOld.symm.trans readNew))
  rw [← spelling] at different edited printed
  exact publish false file text plain literal head names different cache (by simp) printed edited changed quiet read
end Fit
