import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf
def main (argv : List String) : IO Unit := do
  let [src,dest] := argv | throw (IO.userError "expected source and output")
  let b ← IO.FS.readBinFile src
  let a : FlagArgs := {values := [("--set-soname", .inl "changed"),("--set-rpath",.inr "/s".toUTF8)]}
  let (out,some reached) ← ordinaryPathStage a {} b false (← ordinaryPathInput a b)
    | throw (IO.userError "no reached SET")
  let pe ← ordinaryPathInput a out
  let some dyn := pe.elf.dynamicIdx.bind (pe.elf.sections[·]?) | throw (IO.userError "missing dynamic")
  let rows := pe.elf.dynamic.getD #[]
  let some i := rows.findIdx? (·.tag == .rpath) | throw (IO.userError "missing secondary")
  let some r := rows.find? (·.tag == .runpath) | throw (IO.userError "missing primary")
  let wrong := Encoder.splice out (dyn.offset.val+16*i+8) (Writer.writeU64 r.value)
  for (label,x) in [("issued",out),("stale secondary",wrong)] do
    match pathBytes a {} b x (reached := some reached) with
    | .ok _ => IO.println (label ++ " accepted")
    | .error e => IO.println (label ++ " rejected: " ++ e)
  let counted := "/s".toUTF8 ++ ByteArray.mk #[0,116]
  let countedArgs : FlagArgs := {values := [("--set-soname",.inl "changed"),("--set-rpath",.inr counted),("--output",.inl dest)]}
  try flagFile countedArgs {outputPath := some (System.FilePath.mk dest)} src; IO.println "counted published"
  catch e => IO.println ("counted refused: " ++ e.toString)
