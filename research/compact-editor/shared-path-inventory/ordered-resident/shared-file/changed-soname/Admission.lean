import SonameFile
import WheelOperands
import FileRealization
import Roster
open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image readings pathRetirement assign retainIndices hasProgram place keepDynamicObjects windows
  require Reference.mk Operand.mk Operand.offset observedAt from Editor.Dynamic
open private role idx spelling from Resident
open private held from WheelOperands
open private Image Image.ps Image.dynamic Image.active Image.strtab Image.pool effectiveRead sourcePages
  Row Row.tag Row.value withNamedInput require from Editor.Dynamic

namespace Wheel
private def formerTicket (src old new : ByteArray) : Option {p : Bool × Writes //
    let req := replaceNeeded [(old,new)]
    Delivered src (emit src p.2) req ∧ (p.1 = true → ∀ page, edit src req page = .ok (emit src p.2))} := do
  let req := replaceNeeded [(old,new)]
  let ⟨v,hv⟩ ← acquire (image src)
  let ⟨rs,hr⟩ ← acquire (Image.references v src)
  let ⟨program⟩ ← verified (hasProgram ((Image.ps v)) = true)
  let some _ := rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) | none
  let ⟨support,orig⟩ ← acquire (Image.editReads v src rs req)
  let ⟨retired,ret⟩ ← acquire (pathRetirement v src support.2 rs req false)
  let ⟨empty⟩ ← verified (retired = [])
  have retire := ret.trans (congrArg Except.ok empty)
  let ⟨(pool,original),picked⟩ ← acquire (assign (format src) (Image.pool v) rs req false)
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨ix,permit⟩ ← acquire (retainIndices src pool support.2 rs req false original)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ move
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨stored⟩ ← verified (Image.pool fresh = pool)
  let ⟨ops,ho⟩ ← operands src ws fresh
  let ⟨selected,reread,wanted⟩ ← Fit.referencesAt pool ops ((readings rs).map req) ho stored
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨after,_,freshObj⟩ ← held src ws (Image.objectValues fresh)
  let ⟨same⟩ ← verified (after = os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := freshObj.trans (congrArg Except.ok same)
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  have execute (page : Option Nat) (placement : place v src pool page (some support) false = .ok move) :
      edit src req page = .ok (emit src ws) := by
    exact Fit.licensedRealization hv hr program orig retire picked absent permit placement
      (by simp [ws]) geom keeps reread wanted rfl (by simp)
  return ⟨(pool.size == (Image.pool v).size,ws),by
    constructor
    · refine ⟨execute none placed,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
        os,?_,?_⟩
      · simp [hv,oldObj,bind,Except.bind]
      · simp [geom,obj,bind,Except.bind]
    · intro same page
      change (pool.size == (Image.pool v).size) = true at same
      exact execute page (by simpa only [place,same,ite_true] using placed)⟩


theorem formerAcceptance (src old new : ByteArray) : formerTicket src old new = ticket src old new := by rfl
end Wheel
namespace Editor.Dynamic
private def formerSoname (b : ByteArray) (linked := false) : Except String (Option ByteArray) := do
  if linked then
    let v ← image b
    let visible (s : Entry) (start len : Nat) := !hasProgram (Image.ps v) ||
      effectiveRead (Image.ps v) (sourcePages (Image.ps v) none) (s.file.pos+start) (s.va+start) len
    require (visible (Image.dynamic v) 0 (2*(Header.format b).width*((Image.active v).length+1))) "ambiguous runtime DYNAMIC rows"
    return ← ((Image.active v).findRev? (fun row => Row.tag row == 14)).mapM fun r => do
      let name ← StringPool.lookup (Image.pool v) (Row.value r)
      require (visible (Image.strtab v) (Row.value r) (name.size+1)) "ambiguous runtime SONAME"
      return name
  withNamedInput b none fun dyn _ pool => do
    let names := nameLines 14 pool (← queryWords (Header.format b) (dyn.file.bytes b))
    return (← names.mapM id).getLast?


theorem formerRead (b : ByteArray) (linked : Bool) : formerSoname b linked = soname b linked := by
  cases linked <;> rfl
end Editor.Dynamic

open private readPath withPath withNamedInput require queryName from Editor.Dynamic
open private equalSize from WheelDirectory
namespace Fit.FormerNamed
open Wheel
structure PathInput (src : ByteArray) (ws : Writes) where
  dyn : Entry
  str : Entry
  pool : ByteArray
  words : List WordRow
  bytes : str.file.bytes (emit src ws) = pool
  read : ∀ p, readPath pool words = .ok p → ∀ {α : Type} (use : Entry → Entry → ByteArray → Except String α),
    withPath (emit src ws) use = (do return some (← use dyn str p))

def project (src : ByteArray) (ws : Writes) : Option (PathInput src ws) := do
  let head : Area := ⟨0,64⟩
  let ⟨bounded,room,fixed⟩ ← verified ((∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [head] ws = true)
  let out := emit src ws
  have size := equalSize src ws bounded
  have hdr : out.extract 0 64 = head.bytes src := OldStorage.emit_keeps src ws [head] head fixed (by simp) room
  let ⟨(),ok⟩ ← acquire (Header.check (head.bytes src))
  let ⟨sh,hs⟩ ← projectedTable src ws (head.bytes src) false size
  let ⟨names,hn⟩ ← acquire (Section.stringTable (head.bytes src) sh.2)
  let ⟨bn⟩ ← verified (names.file.stop ≤ src.size)
  let scope := (sh.2,Fit.projected src ws names.file)
  have tableAt : table out (head.bytes src) false = .ok sh := hs
  have scopeAt : namedScope out = .ok scope := by
    simp only [namedScope,Section.scope,Section.inSections,Section.rows,hdr,ok,tableAt,hn,bind,Except.bind,pure,Except.pure]
    rw [show names.file.bytes out = _ from Fit.window src ws names.file bn]
  let ⟨dyn,hd⟩ ← acquire (namedIn scope ".dynamic")
  let ⟨str,ht⟩ ← acquire (namedIn scope ".dynstr")
  let pool := Fit.projected src ws str.file
  let fmt := format (head.bytes src)
  have formatAt : format out = fmt := by
    have byte (j : Nat) (small : j < 64) : (out.extract 0 64)[j]? = out[j]? := by
      by_cases h : j < out.size
      · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
      · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
    simp only [fmt,← hdr,format,byte 4 (by decide),byte 5 (by decide)]
  let ⟨data,db,sb,endByte,aligned⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ src.size ∧ str.file.stop ≤ src.size ∧
    pool[pool.size-1]? = some 0 ∧ dyn.file.pos % fmt.width = 0)
  let ⟨rs,hrows⟩ ← acquire (queryWords fmt (Fit.projected src ws dyn.file))
  have dp : dyn.file.bytes out = Fit.projected src ws dyn.file := Fit.window src ws dyn.file db
  have sp : str.file.bytes out = pool := Fit.window src ws str.file sb
  have db' : dyn.file.stop ≤ out.size := size ▸ db
  have sb' : str.file.stop ≤ out.size := size ▸ sb
  return ⟨dyn,str,pool,rs,sp,fun path seen _ use => by
    change withPath out use = _
    simp [withPath,withNamedInput,scopeAt,hd,data,ht,sp,endByte,db',sb',formatAt,aligned,
      dp,hrows,seen,require,bind,Except.bind,pure,Except.pure]⟩
end Fit.FormerNamed

theorem Fit.namedAdmission (src : ByteArray) (ws : Header.Writes) :
    (FormerNamed.project src ws).map (fun n => (n.dyn,n.str,n.pool,n.words)) =
    (Named.project src ws).map (fun n => (n.dyn,n.str,n.pool,n.words)) := by
  unfold FormerNamed.project Named.project
  simp only [bind,Option.map_bind]
  repeat' first | rfl | (simp only [Function.comp_apply,Option.map_bind]; apply Option.bind_congr; intro x _; cases x) | (apply Option.bind_congr; intro x _; cases x)
