import RecordSpans
import SourceLoop
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet
namespace CacheFitImage

def versionStep (size : Nat) (origin : List LoadPages → Nat → Nat → Except String Span)
    (available : List LoadPages → Nat → Nat → Except String ByteArray)
    (entries : PathNameRole → Except String (List DemandEntry)) (r : PathNameRole) (acc : List Span) :
    Except String (ForInStep (List Span)) := do
  let mut reads := acc
  let es ← entries r
  let mut spans := []
  if !es.isEmpty then
    let addr ← dynamicValue r.rows 5 "ambiguous pool" "missing pool"
    let pool ← origin r.layers addr r.pool.size
    for e in es do
      reads := versionNameSpans pool e.providerIndex e.provider e.occurrences ++ reads
      spans := e.reads ++ spans
  if r.rows.any (·.1 == 0x6ffffff0) then
    let addr ← dynamicValue r.rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM"
    let count := r.symbols.foldl (fun n syms => max n syms.size) 0
    let _ ← available r.layers addr (count*2)
    spans := ⟨addr,count*2⟩::spans
  for span in spans do
    for j in [:span.len] do
      if let some off ← initialOffset r.layers size (span.pos+j) then
        reads := ⟨off,1⟩::reads
  return .yield reads

def rawStep (src : ByteArray) (v : View) := versionStep src.size
  (fun ls => v.runtimeOrigin (some ls) src)
  (fun ls => v.runtimeBytes (some ls) src)
  (fun r => demandRows v src r.layers r.rows r.pool)
def stepWorld (step : PathNameRole → List Span → Except String (ForInStep (List Span)))
    (w : Nat × List PathNameRole) (acc : List Span) : Except String (ForInStep (List Span)) := do
  return .yield (← forIn w.2 acc step)

theorem versionSteps (src : ByteArray) (s : PathNameSource) : versionResources src s = (do
    let initial ← PathVersionNeeds.sectionsWith versionNameSpans src s.view
    forIn s.worlds initial.flatten.flatten (stepWorld (rawStep src s.view))) := by
  unfold versionResources rawStep versionStep stepWorld
  simp (config := {iota := false}) only [bind_pure]
  congr 1

def stepFrom (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) (acc : List Span) :
    Except String {next // rawStep (emit src ws) v r acc=.ok (.yield next)} := do
  let ⟨entries,seen⟩ ← recordsFrom src ws v r
  let sourceStep := versionStep src.size (fun ls => v.runtimeOrigin (some ls) src)
    (fun ls => v.runtimeBytes (some ls) src) (fun _ => .ok entries) r acc
  let ⟨frame⟩ ← (show Except String (PLift (rawStep (emit src ws) v r acc = sourceStep)) from do
    if h : r.rows.any (·.1 == 0x6ffffff0) then
      let ⟨va,found⟩ ← marked (dynamicValue r.rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM")
      let n := (r.symbols.foldl (fun m syms => max m syms.size) 0)*2
      let ⟨_,left,right⟩ ← CacheRoles.sharedRead src ws v v r.layers r.layers va n
      return ⟨by
        dsimp only [rawStep,sourceStep,versionStep]
        simp only [seen,emit_size,RuntimePathStop.sameOrigin,found,bind,Except.bind]
        dsimp only [n] at left right
        rw [right,left]⟩
    else
      return ⟨by simp only [rawStep,sourceStep,versionStep,seen,emit_size,
        RuntimePathStop.sameOrigin,h,Bool.false_eq_true,if_false,bind,Except.bind]⟩)
  let ⟨.yield next,result⟩ ← marked sourceStep | throw "unexpected runtime version stop"
  return ⟨next,frame.trans result⟩

def worldFrom (src : ByteArray) (ws : Words) (v : View) (w : Nat × List PathNameRole) (acc : List Span) :
    Except String {next // stepWorld (rawStep (emit src ws) v) w acc=.ok (.yield next)} := do
  let ⟨next,h⟩ ← CacheRoles.sourceLoop _ (stepFrom src ws v) w.2 acc
  return ⟨next,by simp only [stepWorld,h,bind,Except.bind,pure,Except.pure]⟩

def versionSpans (src : ByteArray) (ws : Words) (t : PathNameSource) (initial : List (List (List Span)))
    (h : PathVersionNeeds.sectionsWith versionNameSpans (emit src ws) t.view=.ok initial) :
    Except String {reads // versionResources (emit src ws) t=.ok reads} := do
  let ⟨reads,eqn⟩ ← CacheRoles.sourceLoop _ (worldFrom src ws t.view) t.worlds initial.flatten.flatten
  return ⟨reads,by rw [versionSteps,h]; exact eqn⟩
end CacheFitImage
#print axioms CacheFitImage.versionSpans
