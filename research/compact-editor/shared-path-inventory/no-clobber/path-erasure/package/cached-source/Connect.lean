import FittingFlag
import Restricted
import ReusedCacheConstruction
open Editor Header Dynamic FileReading CachedSource ResolutionSearch
namespace CachedSource

variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
private abbrev targetAt (eligible : ByteArray → m Bool) (s : σ) (r : Removed src) (dirs : List ByteArray) :=
  ((monadLift (SearchPath.shrink eligible r.path (Wheel.selected r.names 1) dirs) : StateM σ ByteArray) s).1

structure Package (src : ByteArray) (allowed : String) (eligible : ByteArray → m Bool) (s : σ) (hint readable : ByteArray → Bool) where
  removed : Removed src
  target : ByteArray
  selection : target = targetAt eligible s removed (SearchPath.components allowed.toUTF8)
  pathWrites : Writes
  shortened : ByteArray
  shortening : shortened = emit (emit src removed.ws) pathWrites
  roles : Names
  elected : namedNames? shortened = .ok (some roles)
  desc : ByteArray
  descriptor : resolve (m := Id) hint readable roles = .ok desc
  first : Writes
  second : Writes
  final : Final src shortened target desc
  schedule : final.out = emit (emit shortened first) second
  finalNames : FitPath.FreshNames final.out (FitPath.namesAfter removed.names target) target
  notes : ResolutionNote.inspect final.out = .ok ⟨some (some desc),[desc]⟩
  run : ∀ (file : String) w env wr next (P : Void IO.RealWorld → Prop),
    file.startsWith "-" = false → (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env →
    SearchPath.readFile file env = .ok src wr →
    Recorded.Opened src (Recorded.answerM eligible s removed.path (Wheel.selected removed.names 1) (SearchPath.components allowed.toUTF8)).2.2 wr next →
    Snapshot P roles hint readable → P next →
    ∃ t, P t ∧ ResolutionSearch.descriptor roles none next = .ok (.ok desc) t ∧
      mainBytes ((argv file allowed).map String.toUTF8) w = CommandLaw.writeResult file final.out t

def connect (src : ByteArray) (allowed : String) (eligible : ByteArray → m Bool) (s : σ)
    (hint readable : ByteArray → Bool) (place : ∀ file d, ReusedCache.Placement file d) : Option (Package src allowed eligible s hint readable) := do
  let r ← remove src
  let dirs := SearchPath.components allowed.toUTF8
  let t := targetAt eligible s r dirs
  let ⟨header,diff,one,legacy⟩ ← verified ((check src).toOption = some () ∧ r.path ≠ t ∧ Wheel.selected r.names 29 = [r.path] ∧ Wheel.selected r.names 15 = [])
  let mid := emit src r.ws
  let ⟨(_,ws),fresh,delivered,_,_⟩ ← FitPath.assignment mid t r.names false
  let shr := emit mid ws
  let ⟨edit⟩ ← flag mid t ws r.unmarked delivered
  let ⟨some ns,elected⟩ ← Wheel.acquire (namedNames? shr) | none
  let ⟨d,values⟩ ← Wheel.acquire (resolve (m := Id) hint readable ns)
  let ⟨first,second,_,published,obs,absent⟩ ← ReusedCache.buildWith shr d (place shr d)
  let final := emit (emit shr first) second
  let joint := first ++ second
  have joined : emit shr joint = final := List.foldl_append
  let ⟨pool,selected⟩ ← Wheel.acquire (Section.namedEntry src ".dynstr".toUTF8)
  let ⟨held⟩ ← verified (Fit.projected shr joint pool.file = pool.file.bytes shr)
  let ⟨g,geo⟩ ← Wheel.predicted shr joint
  let ns' := FitPath.namesAfter r.names t
  let ⟨after⟩ ← FitPath.fittingNames shr joint g ns' t geo false
  let ⟨tags⟩ ← verified (ns'.filter (fun row => row.1 == 15 || row.1 == 29) = [(29,t)])
  have changed (out : ByteArray) (path : printPath? out = .ok (some t)) : out ≠ src := fun eq =>
    diff (Option.some.inj (Except.ok.inj (r.input.2.2.symm.trans (eq ▸ path))))
  have after' : FitPath.FreshNames final ns' t := joined ▸ after
  have kept : pool.file.bytes final = pool.file.bytes shr := by
    simpa only [Fit.projected,View.schedule_eq,View.source,Area.bytes,joined] using held
  let f : Final src shr t d := ⟨final,published,pool,selected,kept,ns',after'.2.1,tags,changed _ after'.2.2⟩
  return ⟨r,t,rfl,ws,shr,rfl,ns,elected,d,values,first,second,f,rfl,after',obs,fun file _ _ _ _ _ plain quiet read opens sn hp =>
    restricted file allowed r t shr f (okOfSome header) one legacy diff (changed _ fresh.2.2) edit absent elected values plain quiet read
      (Recorded.selectedM src r.path eligible s (Wheel.selected r.names 1) dirs opens) sn hp⟩
end CachedSource
