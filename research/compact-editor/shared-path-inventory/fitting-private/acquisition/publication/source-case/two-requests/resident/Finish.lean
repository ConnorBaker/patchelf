import Resident
set_option linter.unusedSimpArgs false
open Editor Editor.Dynamic
open private Image Reference Operand Role.isPath Image.ps Image.strtab Image.pool Image.references Image.dynamicObjects Image.editReads Reference.name Reference.toOperand Operand.role Operand.index Operand.width
  image readings pathRetirement assign hasProgram place keepDynamicObjects windows require from Editor.Dynamic
namespace Resident
def winner (pool : ByteArray) (req : Request) (r : Reference) : Nat :=
  let i := Operand.index (Reference.toOperand r)
  (firstStored pool i (req (Operand.role (Reference.toOperand r),Reference.name r)).2).getD i

theorem finish {src req v rs support fresh again ws}
    (srcImage : image src = .ok v) (program : hasProgram (Image.ps v) = true)
    (refs : Image.references v src = .ok rs) (original : Image.editReads v src rs req = .ok support)
    (noPath : pathRetirement v src support.2 rs req false = .ok [])
    (indices : assign (Header.format src) (Image.pool v) rs req false = .ok (Image.pool v,ws))
    (uncached : cacheMarker src = false) (permit : Header.preserves src support.2 ws = true)
    (geom : image (Header.emit src ws) = .ok fresh)
    (objects : ∃ os, Image.dynamicObjects v src = .ok os ∧ Image.dynamicObjects fresh (Header.emit src ws) = .ok os)
    (reread : Image.references fresh (Header.emit src ws) = .ok again)
    (requested : readings again = (readings rs).map req) (page : Option Nat) :
    edit src req page = .ok (Header.emit src ws) := by
  have keeps : keepDynamicObjects v fresh src (Header.emit src ws) = .ok () := by
    obtain ⟨_,h,k⟩ := objects
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [h,k,bind,Except.bind,beq_self_eq_true]; rfl
  have yes (msg : String) : require true msg = .ok () := rfl
  have stay : place v src (Image.pool v) page (some support) false = .ok [] := by simp [place]; rfl
  simp only [edit,realize,witness_ok srcImage,bind,Except.bind,witness_ok refs,program,Bool.true_or,yes,
    witness_ok original,witness_ok noPath,show Header.emit (Image.pool v) [] = Image.pool v from rfl,
    indices,uncached,Bool.not_false,Bool.or_true,permit,stay,List.map_nil,List.append_nil,
    Bool.false_and,Bool.false_eq_true,ite_false,witness_ok geom,keeps,witness_ok reread,requested,
    windows,List.all_nil,eq_self,and_self,dite_true]
  let rest := ws ++ List.map (fun x : Nat × ByteArray => ((Image.strtab v).file.pos+x.1,x.2)) [] ++ []
  have ge : image (Header.emit src rest) = .ok fresh := by simpa [rest] using geom
  have rf : Image.references fresh (Header.emit src rest) = .ok again := by simpa [rest] using reread
  dsimp only [rest] at ge rf
  simp only [witness_ok ge,keeps,witness_ok rf,requested,eq_self,and_self,dite_true]
  rfl
end Resident
