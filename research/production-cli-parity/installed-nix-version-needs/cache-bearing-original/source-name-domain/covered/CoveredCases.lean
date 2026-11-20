import CoveredRoles
import ForceRoleJudge
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.ForceRole
private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
private def src := bytes [0,97,97,0,0,120,0]
private def pool : Span := ⟨0,7⟩
private def rows : Array (Nat × Nat) := #[(29,1),(1,2),(14,4),(1,2)]
private def check (label : String) (words : Words) (text : ByteArray) (oldOK newOK : Bool) : IO Unit := do
  let p := poolCells src [] pool
  let raw := (coveredRows src text p [] words pool pool rows rfl).isOk
  let old := (certify (pool.bytes src) (poolCells src words pool) text rows).isOk
  unless raw==newOK && old==oldOK do throw (IO.userError s!"{label}: actual {raw}/{old}")
  IO.println s!"{label}: historical={old} original-resources={raw}"

def main : IO Unit := do
  let ba := bytes [98,97]
  let bb := bytes [98,98]
  check "duplicate retained suffix and new fitting path with equal partial overlap" [(⟨1,3⟩,ba.push 0),(⟨2,2⟩,bytes [97,0])] ba true true
  check "retained suffix changed" [(⟨1,3⟩,bb.push 0)] bb false false
  check "extra byte in place of first terminator" [(⟨1,3⟩,bytes [98,97,120])] ba false false
  check "split requested spelling across two assignments" [(⟨1,1⟩,bytes [98]),(⟨2,2⟩,bytes [97,0])] ba true true
  check "requested embedded NUL" [(⟨1,3⟩,bytes [98,0,0])] (bytes [98,0]) false false
  check "original gap and terminator supply remaining bytes" [(⟨1,1⟩,bytes [98])] ba true true
  let copied := bytes [0,97,97,0,0,120,0,0,97,97,0,0,120,0]
  let other : Span := ⟨7,7⟩
  let split : Words := [(⟨8,1⟩,bytes [98]),(⟨10,1⟩,bytes [0])]
  let covered := coveredRows copied ba (poolCells copied [] pool) [] split pool other rows rfl
  unless covered.isOk do throw (IO.userError "distinct original pool origins rejected")
  let oldOK := (certify (poolCells copied [] pool) (poolCells copied split other) ba rows).isOk
  unless oldOK do throw (IO.userError "historical distinct origin failed")
  IO.println "distinct old and target pool origins, interior original byte, assigned terminator: both true"
  let words : Words := [(⟨1,3⟩,ba.push 0),(⟨1,3⟩,bb.push 0)]
  unless (assigned words 2 == some 97 && assigned words.reverse 2 == some 98 &&
    decide (Licensed src words []) == false && decide (Licensed src words.reverse []) == false) do
    throw (IO.userError "overlap priority or scalar licence differs")
  let f : Format := ⟨true,false⟩
  let table := (bytes (List.replicate 48 0)).data.set! 24 4
  let .ok got := StoredRunpath.names f ⟨table⟩ src | throw (IO.userError "symbol reader refused")
  unless got == #[none,some ByteArray.empty] do throw (IO.userError "NoName/empty distinction lost")
  IO.println "symbol name index 0 = none; index 4 = some empty; conflicting assignments refused in both orders"
