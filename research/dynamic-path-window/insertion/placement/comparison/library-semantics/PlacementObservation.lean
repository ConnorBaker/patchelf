import Mathlib.Logic.Function.Basic
import RuntimeEntryMeaning
import GapInsertion

namespace ElfDenotation.PlacementObservation
open Growth DirectSpecification LocalRoles.RoleCore

def canInsert (mode : RequestedEffects.PathMode) (path : Text) (src : Buffer) : Bool :=
  match DirectBoundary.readBoundary src >>= fun doc => GapInsertion.constructReusing src doc mode path with
  | .ok _ => true
  | .error _ => false

/-- The requested view depends only on the semantic input, including its error channel. -/
theorem requested_factors (mode : RequestedEffects.PathMode) (path : Text) :
    Function.FactorsThrough (fun src => (runtimeEntries src).map (pathMeaning (some (mode,path))))
      runtimeEntries := fun _ _ h => congrArg _ h

/-- Certify a pair of actual source buffers distinguishing meaning from placement feasibility. -/
def distinguish (a b : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String (PLift (¬ Function.FactorsThrough (canInsert mode path) runtimeEntries)) := do
  let old ← MonadAttach.attach (runtimeEntries a)
  let other ← MonadAttach.attach (runtimeEntries b)
  if same : old.val = other.val then
    if first : canInsert mode path a = true then
      if second : canInsert mode path b = false then
        return ⟨fun factors => by
          have eq := factors (old.property.trans ((congrArg Except.ok same).trans other.property.symm))
          rw [first,second] at eq
          cases eq⟩
      else throw "second input also admits insertion"
    else throw "first input refuses insertion"
  else throw "ordered meanings differ"
end ElfDenotation.PlacementObservation

def main (args : List String) : IO Unit := do
  let [first,second,text] := args | throw (IO.userError "FIRST SECOND RUNPATH")
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    let a := ElfDenotation.Growth.Buffer.ofByteArray (← IO.FS.readBinFile first)
    let b := ElfDenotation.Growth.Buffer.ofByteArray (← IO.FS.readBinFile second)
    match ElfDenotation.PlacementObservation.distinguish a b .runpath ⟨bytes,h⟩ with
    | .ok _ => IO.println "Equal ordered meanings; insertion succeeds only on the first input."
    | .error e => throw (IO.userError e)
  else throw (IO.userError "NUL in path")
