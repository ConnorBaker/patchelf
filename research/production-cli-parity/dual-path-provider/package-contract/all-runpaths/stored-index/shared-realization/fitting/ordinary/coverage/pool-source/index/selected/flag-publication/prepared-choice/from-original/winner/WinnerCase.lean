import PublicWinner
open Patchelf Elf ClassView CLI MappedPathSet Moved.Publication PackageRpath.Publication

def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "SOURCE DEST")
  let src ← IO.FS.readBinFile file
  let raw := "$ORIGIN/../lib".toUTF8
  let r ← IO.ofExcept (Winner.fromOriginal src raw)
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let cfg : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let a := forceArgs raw dest #[file]
  let pair ← Winner.selected a cfg src pe (r.val.move.clean,some r.val.move.clean)
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles absent")
  let some after ← IO.ofExcept (pathNameSource pair.1) | throw (IO.userError "winner roles absent")
  let b ← IO.ofExcept (initialObjectsAt src before)
  let c ← IO.ofExcept (initialObjectsAt pair.1 after)
  IO.ofExcept (retainObjectValues src pair.1 b c)
  IO.ofExcept (PathVersionNeeds.check src before pair.1 after)
  let old ← IO.ofExcept (osPathPayloads src)
  let new ← IO.ofExcept (osPathPayloads pair.1)
  unless normalize after.meaning == setMeaning before.meaning raw true && old == new && pair.2 == some pair.1 do
    throw (IO.userError "winner observation changed")
  commitPrepared a cfg ⟨file⟩ src pair
  IO.println s!"winner {pair.1.size}, pool={pair.1 == r.val.move.clean}, requested roles, versions, objects, OS and warning checked"
