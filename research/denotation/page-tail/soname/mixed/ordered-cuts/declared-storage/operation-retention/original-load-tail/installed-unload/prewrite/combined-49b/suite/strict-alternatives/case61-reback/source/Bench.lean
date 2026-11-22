import Case
import Resource
open Reback Patchelf.Elf Patchelf.Elf.ClassView

@[noinline] def assigned (b raw : ByteArray) := do
  let g ← fromSource b raw pure
  let () ← rights g b raw false (afterStop g) (throughProgram g)
  return (sizeOfPlan g b raw)

@[noinline] def forecast (b raw : ByteArray) := do
  let g ← fromSource b raw pure
  let lo := afterStop g; let hi := throughProgram g; let size := sizeOfPlan g b raw
  let () ← rights g b raw false lo hi
  let q ← shadow g b raw false
  let v ← preview q size
  let mut both := true
  for mode in [ProgramTableUse.linuxMain,.glibcOpened] do
    let (old,_) ← world b mode
    let (next,_) ← selected q size mode
    both := both && covers old g b.size lo hi 0 && covers next g size lo hi g.shift
  return if both then v.segments.size else 0

@[noinline] def observedWhole (b raw : ByteArray) := do
  let g ← fromSource b raw pure
  let out ← rebackPath b raw false
  let pool ← linkedBytes out
  need (pool == livePool g b raw && (out.extract (g.pool.file.pos+g.index)
    (g.pool.file.pos+g.index+g.old.size+1)).data.all (· == 0)) "postcondition"
  let mut n := 0
  for mode in [ProgramTableUse.linuxMain,.glibcOpened] do
    let (d,_,_) ← actualRead b out g mode
    n := n+d
  need (n == 0) "changed initial bytes"
  return out.size
def runTiming (tag : String) (f : ByteArray → ByteArray → Except String Nat) (b : ByteArray) (n : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for i in [:n] do
    let raw := if i%2==0 then "/x".toUTF8 else "/new-and-long".toUTF8
    sum := sum+(←IO.ofExcept (f b raw))
  IO.println s!"{tag} {n} {sum} {(←IO.monoNanosNow)-start}"
def main (args : List String) : IO Unit := do
  let [file,count] := args | throw (IO.userError "source iterations")
  let b ← IO.FS.readBinFile file
  let n := count.toNat?.getD 1
  runTiming "allocation-only" (fun b raw => ByteArray.size <$> rebackPath b raw false) b n
  runTiming "original-rights" assigned b n
  runTiming "physical-construction-plus-fresh-consumer" observedWhole b n
  runTiming "strict-forecast-plus-rights" forecast b n
  runTiming "single-schedule-both-modes-and-fresh-pool" (fun b raw => do
    let g ← qualify b raw false ⟨4096,4096⟩ [.linuxMain,.glibcOpened]
    return sizeOfPlan g.val b raw) b n
  runTiming "certify-then-construct" (fun b raw => do
    let _ ← qualify b raw false ⟨4096,4096⟩ [.linuxMain,.glibcOpened]
    return (← rebackPath b raw false).size) b n
