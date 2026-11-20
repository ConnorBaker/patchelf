import Eq
open Patchelf.Elf.ClassView

private def probe (rows : List (Nat × Nat × Nat × Nat)) (file va width : Nat) :
    Except String Nat := Id.run do
  let v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],Array.replicate rows.length ⟨1,⟨0,0⟩,4,0⟩⟩
  let fields := fun i (slot : Slot) =>
    let (off,addr,fs,ms) := rows[i]?.getD (0,0,0,0)
    match slot with
    | .kind => 1 | .offset => off | .address => addr | .fileSize => fs | .memorySize => ms | _ => 0
  return v.backingOriginWith file fields va width

def main : IO Unit := do
  let full := (0,10,8,8)
  let short := (8,10,1,8)
  let past := (99,10,8,8)
  let empty := (8,18,0,0)
  let missing := Except.error "ambiguous or missing LOAD backing"
  let partialError := Except.error "partial or zero-fill LOAD backing"
  let beyond := Except.error "LOAD file backing ends outside the file"
  let samples : List (String × List (Nat × Nat × Nat × Nat) × Nat × Nat × Except String Nat) := [
    ("no owner", [], 10, 2, missing), ("last byte", [full], 17, 1, .ok 7),
    ("exclusive end zero", [full], 18, 0, .ok 8), ("empty LOAD zero", [empty], 18, 0, .ok 8),
    ("two zero owners", [full,empty], 18, 0, missing),
    ("equal origins", [full,full], 10, 2, missing),
    ("late partial beats ambiguity", [full,full,short], 10, 2, partialError),
    ("first outside wins", [past,short], 10, 2, beyond),
    ("first partial wins", [short,past], 10, 2, partialError)]
  for (name, rows, va, n, expected) in samples do
    let result := probe rows 8 va n
    if reprStr result != reprStr expected then throw (IO.userError s!"{name}: {repr result}")
    IO.println s!"{name}: {repr result}"
