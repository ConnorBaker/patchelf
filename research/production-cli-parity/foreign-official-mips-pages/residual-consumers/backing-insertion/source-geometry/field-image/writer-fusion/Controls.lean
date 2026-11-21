import Fusion
open Patchelf Elf ClassView
open Patchelf.Research.FieldFusion

def main : IO Unit := do
  let f : Format := ⟨false,false⟩
  let schema : Schema := [(.value,1)]
  let source : ByteArray := ⟨#[1,2,3,4]⟩
  let changed ← IO.ofExcept (f.put source schema 0 .value 7)
  let fromSource := source.copySlice 0 changed 1 1
  let fromTarget := changed.copySlice 0 changed 1 1
  unless fromSource == ⟨#[7,1,3,4]⟩ && fromTarget == ⟨#[7,7,3,4]⟩ do
    throw (IO.userError "source/current copy discriminator failed")
  let first ← IO.ofExcept (f.put source schema 0 .value 7)
  let last ← IO.ofExcept (f.put first schema 0 .value 9)
  let reversed ← IO.ofExcept (do let b ← f.put source schema 0 .value 9; f.put b schema 0 .value 7)
  unless last == ⟨#[9,2,3,4]⟩ && reversed == ⟨#[7,2,3,4]⟩ do
    throw (IO.userError "ordered alias discriminator failed")
  let p : PlacementWrites := ⟨source.size,#[]⟩
  let q ← IO.ofExcept (p.word schema 0 .value 7)
  let q := q.copy source.size 0 1 1
  let out ← IO.ofExcept (q.apply f source source)
  unless out == fromSource && q.size == out.size do throw (IO.userError "actual tape diverged")
  for (s,d,n) in [(0,1,1),(0,10,2),(3,2,8),(9,2,8),(0,0,0)] do
    let p := p.copy source.size s d n
    let out ← IO.ofExcept (p.apply f source source)
    unless p.size == out.size do throw (IO.userError "copy clipping size diverged")
  let putError := f.put source schema 9 .value 1
  let tapeError := do let q ← p.word schema 9 .value 1; q.apply f source source
  unless (match putError,tapeError with | .error a,.error b => a==b | _,_ => false) do throw (IO.userError "error mismatch")
  IO.println "source-copy=[7,1,3,4]; target-copy=[7,7,3,4]; aliases=9/7; tape/source-copy equal; five clipping cases; exact error: PASS"
