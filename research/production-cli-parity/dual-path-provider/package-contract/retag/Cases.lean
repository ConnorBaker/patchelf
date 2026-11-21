import Qualify
open Patchelf.Elf ClassView RetagPackage

def main (argv : List String) : IO Unit := do
  if let ["malformed-sht",bad] := argv then
    let bytes ← IO.FS.readBinFile bad
    if (read bytes).isOk then throw (IO.userError "shared tables accepted malformed section extent")
    IO.println "shared tables rejected malformed section extent"
    return
  if let ["section-link",bad] := argv then
    let bytes ← IO.FS.readBinFile bad
    let _ ← IO.ofExcept (read bytes)
    if (linkedRead bytes).isOk then throw (IO.userError "linked pool alteration escaped observation")
    IO.println "runtime paths decoded; linked names refused"
    return
  let [input,output,pos,absolute] := argv | throw (IO.userError "expected input, output, selected byte position, store directory")
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let some position := pos.toNat? | throw (IO.userError "bad position")
  let ⟨predicted,_⟩ ← IO.ofExcept (source src position)
  let before ← IO.ofExcept (read src)
  let after ← IO.ofExcept (read out)
  let afterLinked ← IO.ofExcept (linkedRead out)
  unless predicted == afterLinked do throw (IO.userError "linked observation differs")
  unless predicted == after do throw (IO.userError "runtime observation differs")
  let package := "$ORIGIN/../lib".toUTF8
  let stored := absolute.toUTF8
  unless SelectedPath.active before == some (29,package) &&
      SelectedPath.active after == some (29,stored) do throw (IO.userError "unexpected tag or text")
  let context : Context ByteArray ByteArray := {
    expand := fun text => [text]
    env := [], fallback := [], resident := fun _ => none
    lookup := fun name dir =>
      if dir == package then some ("<package>/lib/".toUTF8 ++ name)
      else if dir == stored then some (stored ++ "/".toUTF8 ++ name) else none }
  let repeated := #[(1,"same".toUTF8),(1,"same".toUTF8)]
  unless context.provider 0 repeated == some none && context.provider 1 repeated == some none &&
      context.provider 2 repeated == none do throw (IO.userError "duplicate occurrence lost")
  unless (context.provider 3 after).isNone do throw (IO.userError "absent fourth ordinal")
  for (soname,ordinal) in ["libdl.so.2","libc.so.6"].zipIdx do
    let name := soname.toUTF8
    let localId := "<package>/lib/".toUTF8 ++ name
    let storeId := stored ++ "/".toUTF8 ++ name
    unless context.provider ordinal before == some (some localId) && context.provider ordinal after == some (some storeId) do
      throw (IO.userError "private/store provider differs from expected")
    let resident := {context with resident := fun _ => some "already open".toUTF8}
    unless resident.provider ordinal after == some (some "already open".toUTF8) do throw (IO.userError "lost resident")
    let direct := {context with expandName := fun _ => "relative/lib".toUTF8, direct := fun n => some n}
    unless direct.provider ordinal after == some (some "relative/lib".toUTF8) do throw (IO.userError "direct path lost")
    IO.println s!"{soname}: private -> store; already-open override retained"
