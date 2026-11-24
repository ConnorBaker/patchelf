import NumericSource
open Editor Header Dynamic
open private Row Row.mk Row.tag Row.value Row.operand Image Image.dynamicOperands Image.active Operand Operand.role Operand.mk
  Operand.offset Operand.width Operand.index stringTag from Editor.Dynamic
namespace PackageOperands

def newNeeded (n : Nat) (r : Row) := if Row.tag r == 1 then Row.mk (Row.tag r) n (Row.operand r) else r

def update (n : Nat) (op : Operand) : Operand :=
  if Operand.role op = .dynamic 1 ∨ Operand.role op = .versionFile then
    Operand.mk (Operand.role op) (Operand.offset op) (Operand.width op) n else op

private theorem tag (n : Nat) (r : Row) : Row.tag (newNeeded n r) = Row.tag r := by unfold newNeeded; split <;> rfl
private theorem atPos (n : Nat) (r : Row) : Row.operand (newNeeded n r) = Row.operand r := by unfold newNeeded; split <;> rfl

private theorem last (rs : List Row) (n : Nat) :
    ((rs.map (newNeeded n)).findRev? (fun r => Row.tag r == 14)).map Row.operand =
    (rs.findRev? (fun r => Row.tag r == 14)).map Row.operand := by
  simp only [List.findRev?_eq_find?_reverse,←List.map_reverse,List.find?_map,Function.comp_def,tag,
    Option.map_map,atPos]

theorem dynamicRows {old fresh : Image} (f : Format) (n : Nat)
    (rows : Image.active fresh = (Image.active old).map (newNeeded n)) :
    Image.dynamicOperands fresh f = (Image.dynamicOperands old f).map (update n) := by
  simp only [Image.dynamicOperands,rows,last,List.filter_map,Function.comp_def,tag,List.map_map]
  apply List.map_congr_left
  intro r hr
  by_cases h : Row.tag r = 1
  · simp [newNeeded,update,h]
  · simp only [newNeeded,beq_iff_eq,h,ite_false]
    by_cases s : Row.tag r = 14
    · simp [update,s]; split <;> simp
    · simp [update,s,h]
end PackageOperands
