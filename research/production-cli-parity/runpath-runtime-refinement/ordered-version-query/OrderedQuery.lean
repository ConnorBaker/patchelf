import Patchelf.Elf.MappedRequirements
namespace Patchelf.Research.OrderedQuery
open Patchelf.Elf ClassView MappedVersym VersionReference

private def little : Format := ⟨false,false⟩

/-- Read hash words in ascending symbol order and stop on the first terminal marker. -/
def gnuWords [Monad m] (read : Nat → m Nat) (hash : Nat) : Nat → Nat → m (List Nat)
  | 0, _ => pure []
  | fuel+1, i => do
    let word ← read i
    let tail ← if word.testBit 0 then pure [] else gnuWords read hash fuel (i+1)
    pure (if word/2 = hash/2 then i :: tail else tail)

def gnuWalk (chains : ByteArray) (low hash fuel i : Nat) :=
  Id.run (gnuWords (m := Id) (fun j => little.read chains (4*(j-low)) 4) hash fuel i)

def sysvWalk (edges : Array (Nat × Nat)) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, i =>
    if i = 0 then [] else
    match edges.toList.lookup i with
    | none => []
    | some j => i :: sysvWalk edges fuel j

/-- Ordered ordinals which pass the per-name hash test of the elected i386 table. -/
def candidates (name : ByteArray) : Lookup → List Nat
  | .empty => []
  | .sysv heads edges =>
    let bucket := (sysvHash name).toNat % (heads.size/4)
    sysvWalk edges edges.size (little.read heads (4*bucket) 4)
  | .gnu shift low bloom heads chains =>
    let h := (gnuHash name).toNat
    let word := little.read bloom (4*((h/32) % (bloom.size/4))) 4
    let bucket := little.read heads (4*(h % (heads.size/4))) 4
    if bucket < low || !word.testBit (h%32) || !word.testBit ((h >>> shift)%32) then []
    else gnuWalk chains low h (chains.size/4-(bucket-low)) bucket

abbrev Hit := Nat × ByteArray × Binding

/-- The first accepted named row. A caller can separately interpret version definitions or
supply a restricted object-level policy using only the observed version binding. -/
def winner (name : ByteArray) (accept : Hit → Bool) (route : Lookup) (m : Meaning) : Option Hit :=
  (candidates name route).findSome? fun i => do
    guard (m.2.1[i]? == some (some name))
    let binding ← m.2.2[i]?
    guard (16*(i+1) ≤ m.1.size)
    let hit := (i,m.1.extract (16*i) (16*(i+1)),binding)
    guard (accept hit)
    pure hit

/-- Restricted explicit-version query on ordinary, defined, global functions. The version
number is provided by the caller's definition environment. -/
def definedAt (version : Nat) (hit : Hit) : Bool :=
  let row := hit.2.1
  little.read row 12 1 == 0x12 && little.read row 14 2 != 0 && little.read row 4 4 != 0 &&
    match hit.2.2 with
    | .exact word _ => word &&& 0x7fff == version
    | .imported _ => false

abbrev Inputs := List Lookup × List (Option Meaning)

def inputs (src : ByteArray) (renames : List StoredNeeded.Names) : Except String Inputs := do
  let v ← view src
  let needs ← MappedRequirements.roles v src
  let roles ← lookupRoles v src
  let meanings ← MappedRequirements.bindings v src (roles.map Prod.snd) needs renames
  pure (roles.map Prod.fst, meanings)

/-- Absence of a version table and an unsuccessful lookup in an observed table are distinct. -/
def query (src : ByteArray) (renames : List StoredNeeded.Names) (name : ByteArray) (accept : Hit → Bool) :=
  (fun (i : Inputs) => i.1.zipWith (fun r m => m.map (winner name accept r)) i.2) <$> inputs src renames

end Patchelf.Research.OrderedQuery
