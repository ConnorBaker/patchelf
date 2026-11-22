import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf
def main (argv : List String) : IO Unit := do
  let [src] := argv | throw (IO.userError "expected source")
  let b ← IO.FS.readBinFile src
  let raw := "/s".toUTF8 ++ ByteArray.mk #[0,116]
  let a : FlagArgs := {values := [("--set-soname",.inl "changed"),("--set-rpath",.inr raw)]}
  let (out,some reached) ← ordinaryPathStage a {} b false (← ordinaryPathInput a b)
    | throw (IO.userError "missing executed SET")
  let pe ← ordinaryPathInput a out
  let some dyn := pe.elf.dynamicIdx.bind (pe.elf.sections[·]?) | throw (IO.userError "missing DYNAMIC")
  let some strings := pe.elf.sections[dyn.link.toNat]? | throw (IO.userError "missing strings")
  let rows := pe.elf.dynamic.getD #[]
  let some i := rows.findIdx? (·.tag == .needed) | throw (IO.userError "missing NEEDED row")
  let some path := rows.find? (·.tag == .runpath) | throw (IO.userError "missing RUNPATH row")
  let unlessCounted := out.set! (strings.offset.val+path.value.toNat+3) 117
  let newDependency := Encoder.splice out (dyn.offset.val+16*i+8) (Writer.writeU64 path.value)
  for (label,image) in [("after first NUL",unlessCounted),("unrequested dependency",newDependency)] do
    match pathBytes a {} b image (reached := some reached) with
    | .ok _ => IO.println (label ++ " accepted")
    | .error reason => IO.println (label ++ " rejected: " ++ reason)
  let noneOrText : Option ByteArray := some "/s".toUTF8
  let wrongNames := ClassView.MappedPathSet.mapStrings (fun rs => rs.map fun (tag,value) =>
    (tag,if tag == 1 then noneOrText else value)) reached.expected
  let misleading := {reached with expected := wrongNames}
  let some original ← IO.ofExcept (ClassView.pathNameSource b) | throw (IO.userError "missing original")
  let some target ← IO.ofExcept (ClassView.pathNameSource newDependency) | throw (IO.userError "missing target")
  let visible := ClassView.MappedPathSet.mapStrings fun rs => rs.filter (·.1 != 14)
  let actual := visible (ClassView.MappedPathSet.normalize target.meaning)
  unless actual == visible {wrongNames with symbols := original.meaning.symbols} do
    throw (IO.userError "synthetic reached goal and fresh candidate should agree")
  match pathBytes a {} b newDependency (reached := some misleading) with
  | .ok _ => IO.println "misleading reached witness accepted"
  | .error reason => IO.println ("misleading reached witness rejected: " ++ reason)
