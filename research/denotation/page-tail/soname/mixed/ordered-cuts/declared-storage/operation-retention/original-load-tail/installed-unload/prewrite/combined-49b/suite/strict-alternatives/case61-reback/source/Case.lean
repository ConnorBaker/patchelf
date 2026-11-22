import Backing
open Reback Patchelf.Elf Patchelf.Elf.ClassView

def checkSource (b : ByteArray) (raw : ByteArray) (mode : ProgramTableUse) : Except String (Bool × Bool × Option Nat) := do
  let g ← fromSource b raw pure
  let lo := afterStop g; let hi := throughProgram g
  let size := sizeOfPlan g b raw
  need (g.load.pos+g.load.len == b.size && g.load.len ≤ g.shift && g.pool.file.pos+g.index+g.old.size+1 ≤ b.size &&
    g.load.pos ≤ lo && hi ≤ b.size && 64 ≤ size) "unlicensed original geometry"
  let () ← rights g b raw false lo hi
  let bytes ← shadow g b raw false
  let _ ← identify (slice bytes size 0 64)
  let (old,_) ← world b mode
  let (next,_) ← selected bytes size mode
  return (covers old g b.size lo hi 0,covers next g size lo hi g.shift,← initialOffset next size 132776)

def actualRead (b out : ByteArray) (g : Geometry) (mode : ProgramTableUse) : Except String (Nat × Option Nat × UInt8) := do
  let (a,_) ← world b mode; let (x,_) ← world out mode
  let mut diffs := 0
  let lo := afterStop g; let hi := throughProgram g
  for p in [lo:hi] do
    let addr := address g p
    let left ← initialOffset a b.size addr
    let right ← initialOffset x out.size addr
    if (left.bind (b[·]?)).getD 0 != (right.bind (out[·]?)).getD 0 then diffs := diffs+1
  let (pos,val) ← observed out mode 132776
  return (diffs,pos,val)

def caseMain (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let raw := "/x".toUTF8
    let g ← IO.ofExcept (fromSource b raw pure)
    let out ← IO.ofExcept (rebackPath b raw false)
    for mode in [ProgramTableUse.linuxMain,.glibcOpened] do
      let predicted ← IO.ofExcept (checkSource b raw mode)
      let found ← IO.ofExcept (actualRead b out g mode)
      IO.println s!"{file} {repr predicted} actual {repr found}"
      unless predicted.2.2==found.2.1 do throw (IO.userError "physical origin forecast disagrees")
      if predicted.1 && predicted.2.1 then
        unless found.1 == 0 do throw (IO.userError "admitted changed bytes")
