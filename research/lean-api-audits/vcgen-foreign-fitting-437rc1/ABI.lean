import Lean
namespace StoredNeeded
abbrev Names := ByteArray × ByteArray
structure Q where
  run : ByteArray → Except String Unit
axiom noRuntimeCache (size : Nat) : Q
axiom action (pairs : List Names) (n : Nat) : Nat
abbrev Observation := List Nat × Nat
axiom interpret (src : ByteArray) : Except String Observation
end StoredNeeded
open StoredNeeded (Observation)
namespace ClassView
structure Read where
  bytes : ByteArray → ByteArray
structure View where
  «section» : ByteArray → String → Except String Nat
  compactionReads : Nat → List Read
axiom view (src : ByteArray) : Except String View
axiom linuxMips32 (src : ByteArray) : Bool
axiom need (test : Bool) (why : String) : Except String Unit
axiom eraseDedicatedCacheAfter (src out : ByteArray) : Except String ByteArray
axiom retainRuntimeRelocations (src out : ByteArray) : Except String Unit
axiom replaceSlot (src n : ByteArray) (b : Bool) (page : Nat) (old : Option ByteArray) : Except String ByteArray
end ClassView
namespace MappedRequirements
structure Source where
  dependencies : List ByteArray
axiom elect (src : ByteArray) : Except String (Option Source)
end MappedRequirements
axiom foreignStored (src : ByteArray) (pairs : List StoredNeeded.Names) : Except String ByteArray
axiom retainForeignOperands (src bytes : ByteArray) : Except String Unit
axiom finishWith (src out : ByteArray) (role : Option MappedRequirements.Source) (pairs : List StoredNeeded.Names) : Except String ByteArray
axiom checkObservation (ok : Bool) (obs : Observation) (out : ByteArray) : Except String Unit
axiom effectivePairs (pairs : List StoredNeeded.Names) (deps : List ByteArray) : List StoredNeeded.Names
structure FlagArgs where
  editsSearchPath : Bool
  replacements : List StoredNeeded.Names
abbrev Options := Nat
namespace NeededReplacement
axiom retainForeignOperands (src bytes : ByteArray) : Except String Unit
end NeededReplacement
axiom publishPathFile (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray)))) : IO Unit
