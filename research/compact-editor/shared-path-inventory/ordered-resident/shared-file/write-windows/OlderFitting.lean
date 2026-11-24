import Inclusion
import NixPackage
open Editor Header Dynamic FileReading
open private Image Image.names Image.dynamic Image.strtab Image.active Image.pool image stringTag Row.tag Row.value
  withPath withNamedInput readPath require from Editor.Dynamic
namespace EarlierFitting
open FitPath
/-- Frame the original owners and numeric rows, then interpret the elected pool. -/
def fittingNames (src raw : ByteArray) (i : Nat) (g : Image) (ns : Names) (path : ByteArray)
    (_room : i+raw.size ≤ src.size) (_free : directoryFree src i raw.size = true)
    (fresh : image (emit src [(i,raw)]) = .ok (Fit.Local.inFile g (emit src [(i,raw)]))) :
    Option (PLift (FreshNames (emit src [(i,raw)]) ns path)) := do
  let ws := [(i,raw)]
  let out := emit src ws
  let v ← Fit.BeforeNamed.project src ws
  let ⟨owner,strings,seen⟩ ← verified (v.dyn = Image.dynamic g ∧ v.str = Image.strtab g ∧
    (readPath v.pool v.words).toOption = some path)
  let ⟨roles⟩ ← verified (((Image.active g).filter (fun r => stringTag (Row.tag r)) |>.mapM (m := Except String)
    (fun r => do return (Row.tag r,← StringPool.lookup v.pool (Row.value r)))).toOption = some ns)
  have found : Dynamic.read out = .ok ns := by
    unfold Dynamic.read
    rw [fresh]
    change Image.names (Fit.Local.inFile g out) = _
    simpa only [Image.names,Fit.Local.inFile,← strings,out,v.bytes] using okOfSome roles
  have ⟨both,printed⟩ := Fit.Named.both false out (Fit.Local.inFile g out) path ns fresh found (by
    intro α use
    simpa only [Fit.Local.inFile,owner,strings] using v.read path (okOfSome seen) use)
  return ⟨found,both,printed⟩
end EarlierFitting
open Editor Header Dynamic FileReading
open private Image Image.ss Image.dynamic Image.strtab Image.pool Image.operands Image.operandQuery
  Image.references Image.dynamicObjects Image.objectValues Reference Reference.mk Reference.toOperand
  Reference.name Operand Operand.mk Operand.role Operand.index Operand.width Operand.offset readings image
  geometryQuery windows keepDynamicObjects require place from Editor.Dynamic
open private equalSize from WheelDirectory

namespace EarlierFitting
open FitPath
private def finish (s : Stage src req) (g : ForcedGeometry.Changed src s.writes) :
    Option (PLift ((∀ page, edit src req page = .ok (emit src s.writes)) ∧ StoredPaths src (emit src s.writes) req ∧ KeptObjects src (emit src s.writes))) := do
  let ws := s.writes
  have prior : g.before = s.v := Except.ok.inj (g.original.symm.trans s.input)
  have geom : image (emit src ws) = .ok g.after := g.updated
  have pool : Image.pool g.after = (Image.strtab s.v).file.bytes (emit src ws) := by rw [← prior]; exact g.pool
  let a := (Image.strtab s.v).file
  let localPool := BeforeFit.projected src ws a
  let ⟨bound,room⟩ ← verified (a.stop ≤ src.size ∧ ∀ w ∈ ws, w.1+w.2.size ≤ src.size)
  have sourcePool : Image.pool g.after = localPool := pool.trans (BeforeFit.window src ws a bound)
  let q := (Image.operandQuery g.after src.size).run
  let ⟨nums,hn⟩ ← (witness (q.run src)).toOption
  let ⟨held⟩ ← verified (Fit.Local.permits q src ws = true)
  have numeric : Image.operands g.after (emit src ws) = .ok nums := by
    unfold Image.operands; rw [equalSize src ws room];exact (Fit.Local.same q src ws held).trans hn
  let ⟨rs,refs,wanted⟩ ← Fit.referencesAt localPool nums ((readings s.rs).map req) numeric sourcePool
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
    w.stop ≤ src.size ∧ BeforeFit.projected src ws w = x.2)
  have windowsOk : (windows s.v g.after (emit src ws) s.clean).all
      (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    have read := (BeforeFit.window src ws _ (storage x hx).1).trans (storage x hx).2
    simp only [g.strtab,prior]
    exact decide_eq_true ⟨read,read⟩
  have store : StoredPaths src (emit src ws) req := ⟨_,by
    simp only [pathWindows,s.input,s.references,s.reads,geom,s.retired,bind,Except.bind,pure,Except.pure],
    fun w hw => of_decide_eq_true ((List.all_eq_true.mp windowsOk) w hw)⟩
  have placeFits (page) : place s.v src (emit (Image.pool s.v) s.clean) page (some s.support) false = .ok [] := by
    simp only [place,s.size,beq_self_eq_true,ite_true]; rfl
  return ⟨(fun page => Fit.fileRealization s.input s.references s.program s.reads s.retired s.indexes s.uncached
    s.permitted (placeFits page) (List.append_nil _) geom objects refs wanted windowsOk (by simp)),store,obj,by rw [s.input];exact old,by rw [geom];exact new⟩
/-- A fitting same-tag edit changes only string bytes at the original file offset. -/
def fitting (src path : ByteArray) (ns : Names) :
    Option {ws : Writes // emit src ws ≠ src ∧ FreshNames (emit src ws) (namesAfter ns path) path ∧
      (∀ page, edit src (setSearchPath false path) page = .ok (emit src ws)) ∧ StoredPaths src (emit src ws) (setSearchPath false path) ∧ KeptObjects src (emit src ws)} := do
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
  let ⟨change⟩ ← verified (BeforeFit.projected src s.writes a ≠ a.bytes src)
  return ⟨s.writes,fun same => change ((BeforeFit.window src s.writes a room).symm.trans (congrArg a.bytes same)),by rw [one]; exact printed,completed⟩
end EarlierFitting
open Editor Header Dynamic CommandLaw
open private wanted from NixPackage
namespace EarlierNix
open NixFixup
variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
def withFit (fit : type_of% @FitPath.fitting) (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) : Option (PlanM src eligible state) := do
  let ⟨(),head⟩ ← (witness (check src)).toOption
  let ⟨some ns,found⟩ ← (witness (pathNames? src)).toOption | none
  let [old] := Wheel.selected ns 29 | none
  let ⟨single,noLegacy⟩ ← FileReading.verified (Wheel.selected ns 29 = [old] ∧ Wheel.selected ns 15 = [])
  let path := wanted eligible state old ns
  if same : old = path then
    let ⟨linked,named⟩ ← FileReading.verified ((Dynamic.read src).toOption = some ns ∧ (printPath? src).toOption = some (some old))
    return ⟨ns,old,head,found,single,noLegacy,.keep same ⟨FileReading.okOfSome linked,found,FileReading.okOfSome named⟩⟩
  else
    let ⟨cache⟩ ← FileReading.verified (cacheMarker src = false)
    let ⟨ws,changed,named,success,store,objects⟩ ← fit src path ns
    return ⟨ns,old,head,found,single,noLegacy,.change ws same cache named changed store objects (success none)⟩

def planM (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) : Option (PlanM src eligible state) := do
  let ⟨(),head⟩ ← (witness (check src)).toOption
  let ⟨some ns,found⟩ ← (witness (pathNames? src)).toOption | none
  let [old] := Wheel.selected ns 29 | none
  let ⟨single,noLegacy⟩ ← FileReading.verified (Wheel.selected ns 29 = [old] ∧ Wheel.selected ns 15 = [])
  let path := wanted eligible state old ns
  if same : old = path then
    let ⟨linked,named⟩ ← FileReading.verified ((Dynamic.read src).toOption = some ns ∧ (printPath? src).toOption = some (some old))
    return ⟨ns,old,head,found,single,noLegacy,.keep same ⟨FileReading.okOfSome linked,found,FileReading.okOfSome named⟩⟩
  else
    let ⟨cache⟩ ← FileReading.verified (cacheMarker src = false)
    let ⟨ws,changed,named,success,store,objects⟩ ← EarlierFitting.fitting src path ns
    return ⟨ns,old,head,found,single,noLegacy,.change ws same cache named changed store objects (success none)⟩

def construct (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Option {p : PlanM src eligible state // p.assignment.Facts ∧ p.Published} := do
  let p ← planM src eligible state
  return ⟨p,p.assignment.observations,p.file⟩
end EarlierNix
