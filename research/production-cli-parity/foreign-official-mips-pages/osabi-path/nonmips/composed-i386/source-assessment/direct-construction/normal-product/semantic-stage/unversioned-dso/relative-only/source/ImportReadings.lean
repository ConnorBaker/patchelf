import Patchelf.CLI.Flags
import ImportFrame
import RolePool
import Patchelf.Elf.SourceInsertion.StageModel
open Patchelf Elf CLI ClassView PathVersionNeeds StoredNeeded I386Image
namespace ImportPlacement
abbrev Packet := List (I386Startup × I386Uses)
abbrev Tags := Array (Nat × Nat)
abbrev useCount (uses : Array Use) := uses.foldl (fun n u => max n (u.2.2+1)) 0
abbrev relRead (v : View) (b : ByteArray) (ls : List LoadPages) (rs : Tags) :=
  v.observeRelocationRows b (some ls) rs (fun f _ t _ => i386ImportUses f t) false
structure Inputs (b : ByteArray) where
  v : View
  role : PathNameRole
  names : Array (Option ByteArray)
  result : ∀ d uses, PathVersionNeeds.role b v role = .ok d →
    roleImports b v {role with symbols := #[names]} d = .ok uses →
    i386Imports b = .ok [(i386Startup d,Sum.inr uses),(i386Startup d,Sum.inr uses)]

abbrev Inputs.raw (x : Inputs b) := x.role
abbrev Inputs.named (x : Inputs b) := {x.role with symbols := #[x.names]}
end ImportPlacement
