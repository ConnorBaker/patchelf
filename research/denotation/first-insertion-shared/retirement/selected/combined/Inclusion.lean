import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Dynamic
open private tableExtent from Editor.Dynamic
namespace JointAdmission

/-- The shared owner fields give the selected string-pool plan in the same order. -/
theorem previousPool (f : Header.Format) (base pos va size ptr len : Nat) :
    tableExtent f false base pos va size ++ [f.putWord ptr 0 va,f.putWord len 0 size] =
    [f.putWord base (f.rowOffset false) pos,f.putWord base (f.rowAddress false) va,
     f.putWord base (f.rowSize false) size,f.putWord ptr 0 va,f.putWord len 0 size] := rfl

theorem earlierSuccess (out : ByteArray) (enabled : Bool) (input listing : ByteArray)
    (tag : Nat) (path : ByteArray) (page : Option Nat) :
    rescuePathFlags (.ok out) enabled input listing tag path page = .ok out := rfl

theorem disabled (old : Except String ByteArray) (input listing : ByteArray)
    (tag : Nat) (path : ByteArray) (page : Option Nat) :
    rescuePathFlags old false input listing tag path page = old := by cases old <;> rfl

private theorem orError {tryIt : Except String ByteArray} {prior reason : String}
    (h : (tryIt <|> .error prior) = .error reason) : prior = reason := by
  cases tryIt <;> cases h; rfl

theorem retainedError (old : Except String ByteArray) (enabled : Bool) (input listing : ByteArray)
    (tag : Nat) (path : ByteArray) (page : Option Nat) (reason : String)
    (h : rescuePathFlags old enabled input listing tag path page = .error reason) :
    old = .error reason := by
  cases old with
  | ok => cases h
  | error prior =>
    cases enabled with
    | false => exact h
    | true => exact congrArg Except.error (orError h)

end JointAdmission
