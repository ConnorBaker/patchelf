import Equivalent
open Patchelf Elf ClassView Comparison
private def timed (name : String) (f : Nat → Except String (Array (Nat × Nat))) (n : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut k := 0
  for i in [:n] do k := k + ((f i).toOption.map Array.size).getD 0
  let elapsed := (← IO.monoNanosNow)-start
  IO.println s!"{name} {elapsed/1000} {k}"
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "original")
  let src ← IO.FS.readBinFile path
  let v ← IO.ofExcept (view src)
  let some sec := v.sections.find? (·.kind == 6) | throw (IO.userError "no dynamic")
  let f := v.format
  let row := src.extract sec.file.pos (sec.file.pos+f.dynamic.size)
  let long := (List.replicate 1024 row).foldl ByteArray.append ByteArray.empty ++ ByteArray.mk (Array.replicate f.dynamic.size 0)
  for (label,b,s,n) in [("file",src,sec.file,512),("1024-rows",long,⟨0,long.size⟩,16)] do
    for k in [:5] do
      for prior in (if k%2==0 then [true,false] else [false,true]) do
        let a := fun req => if prior then frozenRows f b s req else Format.rows f b s req
        timed s!"{label}/{prior}" (fun i => a (i%2==0)) n
