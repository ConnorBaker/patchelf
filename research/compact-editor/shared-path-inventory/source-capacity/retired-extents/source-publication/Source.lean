import Admitted
import Rights
import WheelStage
open Editor Header Dynamic FileReading
open private Image Reference Image.ps Image.strtab Image.pool Image.references Image.operands Image.editReads Image.dynamicObjects Image.objectValues readings image assign keepDynamicObjects hasProgram pathRetirement place windows detached from Editor.Dynamic
open private refsIn from Roster
open private held from WheelOperands
namespace Released

def oldAt (v : Image) (i : Nat) (raw : ByteArray) : Area := ⟨(Image.strtab v).file.pos+i,raw.size⟩

structure Plan (src : ByteArray) (req : Request) where
  writes : Writes
  old : List (Nat × ByteArray)
  origin : Nat
  freshBase : Nat
  areas : List Area
  produced : ∃ out, edit src req = .ok out ∧ Realizes src out req ∧
    Framed (emit src writes) out areas
  stored : ∀ w ∈ old, (Area.mk (origin+w.1) w.2.size).bytes (emit src writes) = w.2 ∧
    (Area.mk (freshBase+w.1) w.2.size).bytes (emit src writes) = w.2

def construct (src : ByteArray) (req : Request) : Option (Plan src req) := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src)
  let ⟨rs,hr⟩ ← Wheel.acquire (Image.references v src)
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let ⟨support,hs⟩ ← Wheel.acquire (Image.editReads v src rs req)
  let ⟨clean,hc⟩ ← Wheel.acquire (pathRetirement v src support.2 rs req false)
  let ⟨(pool,ix),ha⟩ ← Wheel.acquire (assign (format src) (emit (Image.pool v) clean) rs req false)
  let ⟨uncached,perm⟩ ← verified (cacheMarker src = false ∧ preserves src support.2 ix = true)
  let ⟨moves,pm⟩ ← Wheel.acquire (place v src pool none (some support) false)
  let ws := ix ++ clean.map (fun (i,b) => ((Image.strtab v).file.pos+i,b)) ++ moves
  let ⟨f,geom⟩ ← Wheel.predicted src ws
  let ⟨st⟩ ← verified (Image.pool f = pool)
  let ⟨ops,op⟩ ← Wheel.operands src ws f
  let ⟨again,letters,names⟩ ← Fit.localRoster pool ops ((readings rs).map req)
  have reread : Image.references f (emit src ws) = .ok again := by
    change (do refsIn (Image.pool f) (← Image.operands f _)) = _
    simpa only [op,st,bind,Except.bind] using letters
  let ⟨os,oldObj⟩ ← Wheel.acquire (Image.dynamicObjects v src)
  let ⟨os',_,newObj⟩ ← held src ws (Image.objectValues f)
  let ⟨ident⟩ ← verified (os' = os)
  have obj : Image.dynamicObjects f (emit src ws) = .ok os := newObj.trans (congrArg Except.ok ident)
  have stays : keepDynamicObjects v f src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  let ⟨conditions⟩ ← verified (∀ w ∈ clean, ∀ t ∈ [v,f], (oldAt t w.1 w.2).stop ≤ src.size ∧
    Fit.projected src ws (oldAt t w.1 w.2) = w.2)
  have window (w) (inside : w ∈ clean) (t) (member : t ∈ [v,f]) :
      (oldAt t w.1 w.2).bytes (emit src ws) = w.2 :=
    (Fit.window src ws _ (conditions w inside t member).1).trans (conditions w inside t member).2
  have all : (windows v f (emit src ws) clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true := by
    apply List.all_eq_true.mpr
    intro w m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true ⟨window x hx v (by simp),window x hx f (by simp)⟩
  have built := admitted (ws := ws) (req := req) (page := none) (support := support) (clean := clean) (pool := pool) (indices := ix) (moves := moves) (fresh := f) (again := again) hv hr program hs hc ha uncached perm pm rfl geom stays reread names all
  return ⟨ws,clean,(Image.strtab v).file.pos,(Image.strtab f).file.pos,rights f support.2,by
    obtain ⟨out,action,branch⟩ := built
    refine ⟨out,action,(edit_reads action).1,?_⟩
    rcases branch with rfl | ⟨trim,selected,rfl⟩
    · exact ⟨Nat.le_refl _,fun _ _ _ => rfl⟩
    · exact detachedFrame selected,fun w h => ⟨window w h v (by simp),window w h f (by simp)⟩⟩
end Released
#print axioms Released.construct
