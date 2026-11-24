import MappedVersions
import Projected
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.ss Image.dynamic Image.active Image.pool Image.operandAbi Image.symbolOperands Image.operandTable
  Image.operandQuery Image.dynamicOperands Image.versionOperandsAt Image.operands Reference Reference.toOperand
  Operand Operand.mk Operand.role Operand.index Operand.width Operand.offset from Editor.Dynamic
open private verified held emptyPool headArea from NumericSource
namespace PackageOperands
deriving instance DecidableEq for Operand

theorem symbolsQuery {old fresh : Image} (head : ByteArray) (f : Format)
    (sections : Image.ss fresh = Image.ss old) (owner : Image.dynamic fresh = Image.dynamic old) :
    Image.symbolOperands fresh head f = Image.symbolOperands old head f := by
  simp only [Image.symbolOperands,sections,owner]

/-- A single original DYNAMIC NEEDED and each original provider cell elect the resident spelling.
    Only the source inventory is checked for order. The output inventory follows by mapping. -/
def mapped (src : ByteArray) (ws : Writes) (old fresh : Image) (n : Nat) (rs : List Reference) (req : Request)
    (rows : Image.active fresh = (Image.active old).map (newNeeded n))
    (sections : Image.ss fresh = Image.ss old) (owner : Image.dynamic fresh = Image.dynamic old) :
    Option (PLift (Image.operands fresh (emit src ws) = .ok ((rs.map (Resident.rewrite (Image.pool fresh) req)).map Reference.toOperand))) := do
  let v := emptyPool fresh; let u := emptyPool old
  let ⟨head,_,headEq⟩ ← held src ws (fetch headArea)
  let f := format head
  let ⟨(),_,abi⟩ ← held src ws (Image.operandAbi v head f)
  let ⟨syms,_,symOld⟩ ← held src ws (Image.symbolOperands u head f)
  have eq := symbolsQuery (old := u) (fresh := v) head f sections owner
  have sym := (congrArg (eval (emit src ws)) eq).trans symOld
  let ⟨_,_,runtime⟩ ← held src ws (Image.operandTable v head f 11 6 11)
  let ⟨needs,vn⟩ ← mappedVersion src ws v head n 0x6ffffffe 0x6ffffffe 0x6fffffff
  let ⟨defs,vd⟩ ← mappedVersion src ws v head n 0x6ffffffd 0x6ffffffc 0x6ffffffd
  let ⟨fixed⟩ ← verified (∀ s ∈ syms, update n s = s)
  let before := Image.dynamicOperands u f ++ syms ++ needs ++ defs
  let ⟨partition⟩ ← verified (rs.map Reference.toOperand = before)
  let ⟨names⟩ ← verified (∀ r ∈ rs, update n (Reference.toOperand r) = Reference.toOperand (Resident.rewrite (Image.pool fresh) req r))
  have basis : before.map (update n) = (rs.map (Resident.rewrite (Image.pool fresh) req)).map Reference.toOperand := by
    rw [←partition,List.map_map,List.map_map]
    exact List.map_congr_left names
  have dyn := dynamicRows (old := u) (fresh := v) f n rows
  have stable : syms.map (update n) = syms := by
    simpa only [List.map_id_fun,id_eq] using (List.map_congr_left (g := id) fixed)
  return ⟨by
    rw [←basis]
    change eval _ (Image.operandQuery fresh _) = _
    unfold Image.operandQuery
    change eval _ (fetch headArea >>= fun head => do
      let f := format head
      Image.operandAbi v head f
      let syms ← Image.symbolOperands v head f
      let _ ← Image.operandTable v head f 11 6 11
      let ns ← Image.versionOperandsAt v head _ 0x6ffffffe 0x6ffffffe 0x6fffffff
      let ds ← Image.versionOperandsAt v head _ 0x6ffffffd 0x6ffffffc 0x6ffffffd
      return Image.dynamicOperands v f ++ syms ++ ns ++ ds) = _
    dsimp only [f] at abi sym runtime dyn
    simp only [evalBind,headEq,okBind,abi,sym,runtime,vn,vd,evalPure,dyn,before,List.map_append,stable]
    rfl⟩
end PackageOperands
