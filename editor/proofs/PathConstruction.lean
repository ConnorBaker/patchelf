import FittingNames
import ForceStage
import FileRealization
import ForcedGeometry
import SourceFile

open Editor Header Dynamic FileReading
open private Image Image.ss Image.dynamic Image.strtab Image.pool Image.operands Image.operandQuery
  Image.references Image.dynamicObjects Image.objectValues Reference Reference.mk Reference.toOperand
  Reference.name Operand Operand.mk Operand.role Operand.index Operand.width Operand.offset readings image
  geometryQuery windows keepDynamicObjects require place from Editor.Dynamic
open private refsIn graph from Roster
open private role idx spelling from Resident

namespace FitPath
private def editedRef (req : Request) (r : Reference) : Reference :=
  let op := Reference.toOperand r
  let (target,name) := req (role r,spelling r)
  Reference.mk (Operand.mk target (Operand.offset op) (Operand.width op) (idx r)) name

private theorem names (req : Request) (rs : List Reference) :
    readings (rs.map (editedRef req)) = (readings rs).map req := by
  simp only [readings,List.map_map]
  apply List.map_congr_left
  intro r _
  rfl

private theorem sizeAfter (src : ByteArray) (ws : Writes)
    (room : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size := by
  induction ws generalizing src with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨p,b⟩ := w
    have h : p+b.size ≤ src.size := room (p,b) List.mem_cons_self
    have size : (b.copySlice 0 src p b.size).size = src.size := by
      simp [ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
    change (emit _ ws).size = _
    rw [ih, size]
    simpa only [size] using fun w hw => room w (List.mem_cons_of_mem _ hw)

def KeptObjects (src out : ByteArray) : Prop := ∃ obs,
  (image src).bind (Image.dynamicObjects · src) = .ok obs ∧ (image out).bind (Image.dynamicObjects · out) = .ok obs

private def finish (s : Stage src req) (g : ForcedGeometry.Changed src s.writes) :
    Option (PLift ((∀ page, edit src req page = .ok (emit src s.writes)) ∧ KeptObjects src (emit src s.writes))) := do
  let ws := s.writes
  have prior : g.before = s.v := Except.ok.inj (g.original.symm.trans s.input)
  have geom : image (emit src ws) = .ok g.after := g.updated
  have pool : Image.pool g.after = (Image.strtab s.v).file.bytes (emit src ws) := by rw [← prior]; exact g.pool
  let a := (Image.strtab s.v).file
  let localPool := Fit.projected src ws a
  let ⟨bound,room⟩ ← verified (a.stop ≤ src.size ∧ ∀ w ∈ ws, w.1+w.2.size ≤ src.size)
  have sourcePool : Image.pool g.after = localPool := pool.trans (Fit.window src ws a bound)
  let q := (Image.operandQuery g.after src.size).run
  let ⟨nums,hn⟩ ← (witness (q.run src)).toOption
  let rs := s.rs.map (editedRef req)
  let ⟨held,elected⟩ ← verified (Fit.Local.permits q src ws = true ∧ nums = rs.map Reference.toOperand)
  have numeric : Image.operands g.after (emit src ws) = .ok nums := by
    unfold Image.operands; rw [sizeAfter src ws room];exact (Fit.Local.same q src ws held).trans hn
  let ⟨spells⟩ ← verified (∀ r ∈ rs, (StringPool.lookup localPool (idx r)).toOption = some (spelling r))
  have refs : Image.references g.after (emit src ws) = .ok rs := by
    change (do refsIn (Image.pool g.after) (← Image.operands g.after _)) = _
    simp only [numeric,sourcePool,bind,Except.bind]
    exact (graph ..).mpr ⟨elected,fun r hr => okOfSome (spells r hr)⟩
  let ⟨obj,old⟩ ← (witness (Image.dynamicObjects s.v src)).toOption
  let ⟨free⟩ ← verified (Fit.Local.permits (Image.objectValues s.v).run src ws = true)
  have objectsSame : Image.objectValues g.after = Image.objectValues s.v := by
    simp only [Image.objectValues,g.sections,g.owner,prior]
  have new : Image.dynamicObjects g.after (emit src ws) = .ok obj := by
    rw [Image.dynamicObjects,objectsSame,Fit.Local.same _ _ _ free]
    exact old
  have objects : keepDynamicObjects s.v g.after src (emit src ws) = .ok () := by
    unfold keepDynamicObjects;split
    · rfl
    · simp only [old,new,bind,Except.bind,beq_self_eq_true];rfl
  let ⟨storage⟩ ← verified (∀ x ∈ s.clean, let w := Area.mk (a.pos+x.1) x.2.size
    w.stop ≤ src.size ∧ Fit.projected src ws w = x.2)
  have windowsOk : (windows s.v g.after (emit src ws) s.clean).all
      (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    have read := (Fit.window src ws _ (storage x hx).1).trans (storage x hx).2
    simp only [g.strtab,prior]
    exact decide_eq_true ⟨read,read⟩
  have placeFits (page) : place s.v src (emit (Image.pool s.v) s.clean) page (some s.support) false = .ok [] := by
    simp only [place,s.size,beq_self_eq_true,ite_true]; rfl
  return ⟨(fun page => Fit.fileRealization s.input s.references s.program s.reads s.retired s.indexes s.uncached
    s.permitted (placeFits page) (List.append_nil _) geom objects refs (names req s.rs) windowsOk),obj,by rw [s.input];exact old,by rw [geom];exact new⟩
def certify (src : ByteArray) (req : Request) (tag : Nat) :
    Option {ws : Writes // ∀ page, edit src req page = .ok (emit src ws)} := do
  let s ← select src req
  let [(tagPos,_),(poolPos,raw)] := s.writes | none
  let g ← ForcedGeometry.certify src tagPos tag poolPos raw
  let ws := s.writes
  let ⟨put⟩ ← verified (ws = ForcedGeometry.writes src tagPos tag poolPos raw)
  let ⟨completed⟩ ← finish s (g.reframe put)
  return ⟨ws,completed.1⟩

/-- A fitting same-tag edit changes only string bytes at the original file offset. -/
def fitting (src path : ByteArray) (ns : Names) :
    Option {ws : Writes // emit src ws ≠ src ∧ FreshNames (emit src ws) (namesAfter ns path) path ∧
      (∀ page, edit src (setSearchPath false path) page = .ok (emit src ws)) ∧ KeptObjects src (emit src ws)} := do
  let s ← select src (setSearchPath false path)
  let [(i,raw)] := s.writes | none
  let ⟨one⟩ ← verified (s.writes = [(i,raw)])
  let ⟨tables,hd⟩ ← (witness (readDirectory src)).toOption
  let ⟨g,hg⟩ ← (witness ((geometryQuery tables).run.run src)).toOption
  let ws := [(i,raw)]
  let ⟨room,free,safe,unchanged⟩ ← verified (i+raw.size ≤ src.size ∧ directoryFree src i raw.size = true ∧
    Fit.Local.permits (geometryQuery tables).run src ws = true ∧ Fit.Local.permits (Image.objectValues g).run src ws = true)
  let ⟨obj,observed⟩ ← (witness ((Image.objectValues g).run.run src)).toOption
  have ⟨original,emitted,_,_⟩ := Fit.Local.geometryObjects src raw i room free tables hd hg safe unchanged observed
  let ⟨printed⟩ ← fittingNames src raw i g (namesAfter ns path) path room free emitted
  let layout : ForcedGeometry.Changed src ws := ⟨_,_,original,emitted,rfl,rfl,rfl,rfl⟩
  let ⟨completed⟩ ← finish s (layout.reframe one)
  let a := Area.mk i raw.size
  let ⟨change⟩ ← verified (Fit.projected src s.writes a ≠ a.bytes src)
  return ⟨s.writes,fun same => change ((Fit.window src s.writes a room).symm.trans (congrArg a.bytes same)),by rw [one]; exact printed,completed⟩
end FitPath
