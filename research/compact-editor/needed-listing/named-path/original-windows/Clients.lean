import WheelInclusion
import WheelFile
import NixPackage
open Editor Header Dynamic FileReading CommandLaw
open private Image Image.objectValues geometryQuery image from Editor.Dynamic
open private finish from PathConstruction
open private wanted from NixPackage
namespace Comparison
namespace WheelCall
open Wheel
def usingPath (read : type_of% @Wheel.retainedPath) (src : ByteArray) (file old new path : String) : Option (Publication src file old new path) := do
  let ⟨firstWrites,stage,finish⟩ ← first src file old new path
  let mid := emit src firstWrites
  let ⟨secondWrites,dependencies⟩ ← second mid old.toUTF8 new.toUTF8
  let out := emit mid secondWrites
  let ⟨named⟩ ← read mid secondWrites path.toUTF8
  let ⟨unmarked⟩ ← verified (cacheMarker mid = false)
  let both := replaceNeeded [(old.toUTF8,new.toUTF8)] ∘ setSearchPath true path.toUTF8
  let ⟨names,original⟩ ← acquire (observe src)
  let ⟨changes⟩ ← verified (names.map both ≠ names)
  have different : out ≠ src := by
    obtain ⟨xs,was,now⟩ := edit_then_reads (stage none) dependencies.1
    obtain rfl := Except.ok.inj (was.symm.trans original)
    intro eq
    change observe out = .ok (xs.map both) at now
    rw [eq,original] at now
    exact changes (Except.ok.inj now).symm
  have remaining : afterPath src mid old.toUTF8 new.toUTF8 path.toUTF8 = pure (some out) := by
    have edited : edit mid (replaceNeeded [(old.toByteArray,new.toByteArray)]) = .ok out := dependencies.1
    have extracted : printPath? out = .ok (some path.toByteArray) := named
    simp [afterPath,ResolutionCache.edit,unmarked,edited,extracted,IO.ofExcept,different]
  return ⟨firstWrites,secondWrites,stage,dependencies,named,different,by
    intro w env wr plain literal quiet read
    rw [finish w env wr plain literal quiet read,remaining]
    apply writeResult_of
    rfl⟩
end WheelCall
namespace FitCall
open FitPath
def usingNames (read : type_of% @FitPath.fittingNames) (src path : ByteArray) (ns : Names) :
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
  let ⟨printed⟩ ← read src raw i g (namesAfter ns path) path room free emitted
  let layout : ForcedGeometry.Changed src ws := ⟨_,_,original,emitted,rfl,rfl,rfl,rfl⟩
  let ⟨completed⟩ ← finish s (layout.reframe one)
  let a := Area.mk i raw.size
  let ⟨change⟩ ← verified (Fit.projected src s.writes a ≠ a.bytes src)
  return ⟨s.writes,fun same => change ((Fit.window src s.writes a room).symm.trans (congrArg a.bytes same)),by rw [one]; exact printed,completed⟩
end FitCall
namespace NixCall
open NixFixup
variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
def usingFitting (fit : type_of% @FitPath.fitting) (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) : Option (PlanM src eligible state) := do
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
    let ⟨ws,changed,named,success,objects⟩ ← fit src path ns
    return ⟨ns,old,head,found,single,noLegacy,.change ws same cache named changed objects (success none)⟩

end NixCall
end Comparison
