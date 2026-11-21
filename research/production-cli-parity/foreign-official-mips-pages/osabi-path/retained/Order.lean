import Patchelf.CLI.Flags
open Patchelf CLI Elf ClassView
def main (args : List String) : IO Unit := do
 let [base,dst] := args | throw (IO.userError "split src and destination")
 let source := (← IO.FS.readBinFile base).set! 7 9
 let path : FlagArgs := {values:=[("--set-rpath",.inr "/nonexistent".toUTF8)]}
 let abi : FlagArgs := {values:=[("--set-os-abi",.inl "sysv")]}
 let both : FlagArgs := {path with values:=abi.values++path.values}
 let stage ← classActions abi source
 let out ← IO.ofExcept (setClassPath stage "/nonexistent".toUTF8 false none 4096 false)
 let v ← IO.ofExcept (view out)
 let named ← IO.ofExcept (v.section out ".dynamic")
 let some run := v.segments.find? (·.kind==2) | throw (IO.userError "runtime table")
 unless named.file.pos != run.file.pos do throw (IO.userError "split required")
 let mut mutated := out
 for span in [run.file] do
  let rows ← IO.ofExcept (v.format.rows out span)
  let [(a,i),(b,j)] := (rows.toList.zipIdx.filter (·.1.1==1)) | throw (IO.userError "two dependencies required")
  unless a.2!=b.2 do throw (IO.userError "distinct ordered dependencies required")
  mutated ← IO.ofExcept (v.format.put mutated v.format.dynamic (span.pos + i*v.format.dynamic.size) .value b.2)
  mutated ← IO.ofExcept (v.format.put mutated v.format.dynamic (span.pos + j*v.format.dynamic.size) .value a.2)
 unless (mipsModePublication stage out "/nonexistent".toUTF8 29).isOk &&
    !(mipsModePublication stage mutated "/nonexistent".toUTF8 29).isOk do
   throw (IO.userError "retained role discriminator")
 for (name,flags,src) in [("group-original",both,source),("path-original",path,source),("path-staged",path,stage)] do
  IO.FS.writeBinFile dst "sentinel".toUTF8
  let status ← (publishPathOrNeeded flags {} dst src mutated).toBaseIO
  let disk ← IO.FS.readBinFile dst
  match status with
  | .ok () => IO.println (name,disk==mutated)
  | .error e => IO.println (name,toString e,disk=="sentinel".toUTF8)
