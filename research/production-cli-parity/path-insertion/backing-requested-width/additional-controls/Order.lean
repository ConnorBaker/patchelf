import Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView
-- Row layout is (start, file offset, file size, memory size).
abbrev R := Nat × Nat × Nat × Nat
def col (rows : List R) (i : Nat) (k : Slot) := Id.run do
  let some (a,p,n,m) := rows[i]? | return 0
  return match k with
  | .kind => 1 | .address => a | .offset => p | .fileSize => n | .memorySize => m | _ => 0
def main : IO Unit := do
  let src ← IO.FS.readBinFile "/usr/bin/true"
  let v ← IO.ofExcept (view src)
  let copy : R := (100,8,8,8)
  let fragment : R := (101,20,2,2)
  let past : R := (100,99,8,8)
  for (name, rows) in [("single",[copy]),("duplicate",[copy,copy]),("empty",[]),
      ("partial-first",[fragment,past]),("badfile-first",[past,fragment]),("dupe-before-partial",[copy,copy,fragment])] do
    for width in [0,4] do
      IO.println (repr (name,width,v.backingWith 100 (col rows) 100 width))
