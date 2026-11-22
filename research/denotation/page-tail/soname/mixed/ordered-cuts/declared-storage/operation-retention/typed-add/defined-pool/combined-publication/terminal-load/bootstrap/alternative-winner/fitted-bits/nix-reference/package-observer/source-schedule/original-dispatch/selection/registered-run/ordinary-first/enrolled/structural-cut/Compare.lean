import Driver
open Patchelf Elf CLI StructuralSet
def main (xs : List String) : IO UInt32 := do
  let [file,dest,text,flag,n] := xs | return 2
  let keep := flag == "keep"
  let raw := text.toUTF8
  let args := (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-rpath",text,"--output",dest,file]
  let src ← IO.FS.readBinFile file
  IO.println s!"original={ (fromOriginal src raw).isSome }"
  let someAlt := fun (_ : System.FilePath) => some (fun _ _ _ _ => some none : StoredAlternative)
  let mut outputs : Option ByteArray := none
  for i in [:n.toNat!+1] do
    for cut in (if i % 2 == 0 then [false,true] else [true,false]) do
      IO.FS.writeBinFile dest "sentinel".toUTF8
      let begin ← IO.monoNanosNow
      let rc ← if cut then routedFlags raw dest file keep args true someAlt
        else runFlags args true (fun _ => [PackageSet.observe raw]) someAlt
      let stop ← IO.monoNanosNow
      let out ← IO.FS.readBinFile dest
      if let some previous := outputs then
        unless previous == out do throw (IO.userError "file differs")
      outputs := some out
      IO.println s!"{cut} {rc} {stop-begin} {out.size}"
  return 0
