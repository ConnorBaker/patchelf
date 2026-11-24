import FittingNames
import WheelStage

open Editor Header Dynamic FileReading
open private image Image.dynamicObjects from Editor.Dynamic

namespace FitPath
def KeptObjects (src out : ByteArray) : Prop := ∃ obs,
  (image src).bind (Image.dynamicObjects · src) = .ok obs ∧ (image out).bind (Image.dynamicObjects · out) = .ok obs

def certify (src : ByteArray) (req : Request) (tag : Nat) :
    Option {ws : Writes // ∀ page, edit src req page = .ok (emit src ws)} := do
  Wheel.withWrites src req fun same ws _ _ action _ => do
    let ⟨fixed⟩ ← verified (same = true)
    let [(_,word),_] := ws | none
    guard (word == (format src).encode tag (format src).width)
    return ⟨ws,action.2 fixed⟩

/-- A fitting same-tag edit changes only string bytes at the original file offset. -/
def fitting (src path : ByteArray) (ns : Names) :
    Option {ws : Writes // emit src ws ≠ src ∧ FreshNames (emit src ws) (namesAfter ns path) path ∧
      (∀ page, edit src (setSearchPath false path) page = .ok (emit src ws)) ∧ StoredPaths src (emit src ws) (setSearchPath false path) ∧ KeptObjects src (emit src ws)} := do
  Wheel.withWrites src (setSearchPath false path) fun same ws g geom action store => do
    let [(i,raw)] := ws | none
    let a := Area.mk i raw.size
    let ⟨fixed,room,change⟩ ← verified (same = true ∧ a.stop ≤ src.size ∧ Fit.projected src ws a ≠ a.bytes src)
    let ⟨printed⟩ ← fittingNames src ws g (namesAfter ns path) path geom
    return ⟨ws,fun eq => change ((Fit.window src ws a room).symm.trans (congrArg a.bytes eq)),printed,
      action.2 fixed,store,action.1.2.2⟩
end FitPath
