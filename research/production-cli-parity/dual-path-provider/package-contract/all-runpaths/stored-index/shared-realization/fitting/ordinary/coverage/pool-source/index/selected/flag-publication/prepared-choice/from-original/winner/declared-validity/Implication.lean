import ValidPairLaw
open Patchelf Elf CLI
namespace Declared
abbrev Pair := ByteArray × Option ByteArray

/-- Source validity is needed only if a distinct emitted file fails the required validator. -/
def decidePair (eligible : Bool) (src : ByteArray) (result : Except String Pair) : Except String Pair := do
  let p ← result
  if !eligible || p.1 == src then return p
  match validateBytes p.1 with
  | .ok () => return p
  | .error err => if (validateBytes src).isOk then throw ("validate: " ++ err.message) else return p

private theorem existing (required : Bool) (p : Pair) :
    preparedPath required (.ok p) = (if required then (validateBytes p.1).mapError (fun e => "validate: "++e.message) |>.map (fun _ => p) else .ok p) := by
  cases required with
  | false => rfl
  | true =>
    cases h : validateBytes p.1 with
    | ok u => cases u;exact onValid true p h
    | error e => exact refused p h

local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq

theorem same (eligible : Bool) (src : ByteArray) (result : Except String Pair) :
    decidePair eligible src result = preparedPath (eligible && (validateBytes src).isOk) result := by
  cases result with
  | error => rfl
  | ok p =>
    rw [existing]
    cases eligible with
    | false => rfl
    | true =>
      by_cases eq : p.1 = src
      · cases old : validateBytes src <;> simp [decidePair,eq,old,Except.isOk,Except.toBool,Except.mapError,Except.map,bind,Except.bind,pure,Except.pure]
      · have neq : (p.1 == src)=false := by simpa using eq
        cases out : validateBytes p.1 <;> cases old : validateBytes src <;>
          simp [decidePair,neq,out,old,Except.isOk,Except.toBool,Except.mapError,Except.map,bind,Except.bind,pure,Except.pure] <;> rfl

def accept (eligible : Bool) (src : ByteArray) (result : Except String Pair) :
    Except String {p // result=.ok p ∧ ((eligible && (validateBytes src).isOk)=true → validateBytes p.1=.ok ())} := do
  match found : decidePair eligible src result with
  | .error e => throw e
  | .ok p => return ⟨p,accepted ((same eligible src result).symm.trans found)⟩
theorem outside (a : FlagArgs) (o : Options) (src proposed : ByteArray)
    (off : movablePath? a o src = none) :
    pathBytes a o src proposed = pathCandidate a o src proposed := by
  simpa only [pathBytes,pathRequiresValid,off,Option.isSome_none,Bool.false_and] using
    relaxed (pathCandidate a o src proposed)
end Declared
