import WheelOperands
open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image readings pathRetirement assign hasProgram place keepDynamicObjects windows
  require Reference.mk Operand.mk Operand.offset observedAt from Editor.Dynamic
open private refsIn graph from Roster
open private role idx spelling from Resident
open private held from NeededOperands
namespace Wheel

def requested (req : Request) (k : Nat) (r : Reference) : Reference :=
  if (req (role r,spelling r)).2 = spelling r then r
  else Reference.mk (Operand.mk (role r) (Operand.offset (Reference.toOperand r)) (Operand.width (Reference.toOperand r)) k) (req (role r,spelling r)).2

theorem chosenNames {src out oldImg fresh rs req name}
    (c : StringPool.Choice (Image.pool oldImg) name) (old : Image.references oldImg src = .ok rs)
    (pool : Image.pool fresh = c.bytes) (numeric : Image.operands fresh out = .ok ((rs.map (requested req c.index)).map Reference.toOperand))
    (roles : ∀ r ∈ rs, (req (role r,spelling r)).1 = role r)
    (changed : ∀ r ∈ rs, (req (role r,spelling r)).2 ≠ spelling r → (req (role r,spelling r)).2 = name) :
    Image.references fresh out = .ok (rs.map (requested req c.index)) ∧
    readings (rs.map (requested req c.index)) = (readings rs).map req := by
  have lookup := Resident.originalSpellings oldImg src old
  obtain ⟨tail,ext⟩ := c.grows
  constructor
  · change (do refsIn (Image.pool fresh) (← Image.operands fresh out)) = _
    simp only [numeric,pool,bind,Except.bind]
    apply (graph ..).mpr
    refine ⟨rfl,?_⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    by_cases eq : (req (role r,spelling r)).2 = spelling r
    · rw [requested,ite_eq_left eq,ext]
      simpa only [idx,spelling] using StringPool.retained _ tail (lookup r hr)
    · rw [requested,ite_eq_right eq]
      change StringPool.lookup c.bytes c.index = .ok _
      rw [changed r hr eq]
      exact c.reads
  · simp only [readings,List.map_map]
    apply List.map_congr_left
    intro r hr
    by_cases eq : (req (role r,spelling r)).2 = spelling r
    · simp only [Function.comp_apply,requested,ite_eq_left eq]
      exact Prod.ext (by simpa only [role,spelling] using (roles r hr).symm)
        (by simpa only [role,spelling] using eq.symm)
    · simp only [Function.comp_apply,requested,ite_eq_right eq]
      exact Prod.ext (by simpa only [role,spelling] using (roles r hr).symm) rfl

def Delivered (src out : ByteArray) (req : Request) : Prop :=
  edit src req none = .ok out ∧ Realizes src out req ∧
    ∃ os, (image src >>= (Image.dynamicObjects · src)) = .ok os ∧
      (image out >>= (Image.dynamicObjects · out)) = .ok os

/-- Predict the two phases from the input, including writes that relocate the
    selected pool. The four-byte version sites are independent of the path tag. -/
def second (src old new : ByteArray) : Option {ws : Writes // Delivered src (emit src ws) (replaceNeeded [(old,new)])} := do
  let req := replaceNeeded [(old,new)]
  let ⟨v,hv⟩ ← acquire (image src)
  let ⟨rs,hr⟩ ← acquire (Image.references v src)
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let some representative := rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) | none
  let ⟨clean⟩ ← verified (0 ∉ new.data)
  let c := StringPool.internAt (Image.pool v) (idx representative) new clean
  let ⟨roles⟩ ← verified (∀ r ∈ rs, (req (role r,spelling r)).1 = role r)
  let ⟨changed⟩ ← verified (∀ r ∈ rs, (req (role r,spelling r)).2 ≠ spelling r → (req (role r,spelling r)).2 = new)
  let ⟨support,orig⟩ ← acquire (Image.editReads v src rs req)
  let ⟨retired,ret⟩ ← acquire (pathRetirement v src support.2 rs req false)
  let ⟨empty⟩ ← verified (retired = [])
  have retire := ret.trans (congrArg Except.ok empty)
  let ⟨(pool,ix),picked⟩ ← acquire (assign (format src) (Image.pool v) rs req false)
  let ⟨chosen⟩ ← verified (pool = c.bytes)
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨permit⟩ ← verified (preserves src support.2 ix = true)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ move
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨stored⟩ ← verified (Image.pool fresh = pool)
  let ⟨ops,ho⟩ ← operands src ws fresh
  let ⟨numeric⟩ ← verified (ops = (rs.map (requested req c.index)).map Reference.toOperand)
  have names := chosenNames c hr (stored.trans chosen) (ho.trans (congrArg Except.ok numeric)) roles changed
  have reread := names.1
  have wanted := names.2
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨after,_,freshObj⟩ ← held src ws (Image.objectValues fresh)
  let ⟨same⟩ ← verified (after = os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := freshObj.trans (congrArg Except.ok same)
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  have yes (msg : String) : require true msg = .ok () := rfl
  return ⟨ws,by
    refine ⟨?_,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
      os,?_,?_⟩
    · let rest := ix ++ List.map (fun x : Nat × ByteArray => ((Image.strtab v).file.pos+x.1,x.2)) [] ++ move
      have hx : rest = ws := by simp [rest,ws]
      have ge : image (emit src rest) = .ok fresh := hx.symm ▸ geom
      have re : Image.references fresh (emit src rest) = _ := hx.symm ▸ reread
      dsimp only [rest] at ge re
      change edit src req none = .ok (emit src ws)
      dsimp only [ws] at geom keeps reread
      simp only [edit,realize,witness_ok hv,bind,Except.bind,witness_ok hr,program,Bool.true_or,yes,witness_ok orig,
        witness_ok retire,show emit (Image.pool v) [] = Image.pool v from rfl,picked,absent,Bool.not_false,Bool.or_true,
        permit,Bool.false_and,placed,List.map_nil,List.append_nil,witness_ok ge,keeps,witness_ok re,
        wanted,windows,List.all_nil,eq_self,and_self,dite_true,Bool.false_eq_true,ite_false]
      rfl
    · simp [hv,oldObj,bind,Except.bind]
    · simp [geom,obj,bind,Except.bind]⟩
end Wheel
