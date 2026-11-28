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

/-- The default placement and the stronger page-independent resident case share the same readings. -/
def assignment (src path : ByteArray) (ns : Names) (allowSet := false) :
    Option {p : Bool × Writes // let out := emit src p.2
      FreshNames out (namesAfter ns path) path allowSet ∧ Wheel.Delivered src out (setSearchPath false path) ∧
      (p.1 = true → ∀ page, edit src (setSearchPath false path) page = .ok out) ∧
      StoredPaths src out (setSearchPath false path)} :=
  Wheel.withWrites src (setSearchPath false path) fun same ws g geom action store => do
    let ⟨printed⟩ ← fittingNames src ws g (namesAfter ns path) path geom allowSet
    return ⟨(same,ws),printed,action.1,action.2,store⟩

/-- A fitting same-tag edit changes only string bytes at the original file offset. -/
def fitting (src path : ByteArray) (ns : Names) :
    Option {ws : Writes // emit src ws ≠ src ∧ FreshNames (emit src ws) (namesAfter ns path) path ∧
      (∀ page, edit src (setSearchPath false path) page = .ok (emit src ws)) ∧ StoredPaths src (emit src ws) (setSearchPath false path) ∧ KeptObjects src (emit src ws)} := do
  let ⟨(same,ws),printed,action,pages,store⟩ ← assignment src path ns
  let [(i,raw)] := ws | none
  let a := Area.mk i raw.size
  let ⟨fixed,room,change⟩ ← verified (same = true ∧ a.stop ≤ src.size ∧ Fit.projected src ws a ≠ a.bytes src)
  return ⟨ws,fun eq => change ((Fit.window src ws a room).symm.trans (congrArg a.bytes eq)),printed,
      pages fixed,store,action.2.2⟩
end FitPath
