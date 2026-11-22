import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI MappedPathSet
def main (xs : List String) : IO Unit := do
  let [source,output] := xs | throw (IO.userError "source proposed")
  let src ← IO.FS.readBinFile source
  let b ← IO.FS.readBinFile output
  let a : FlagArgs := {values:=[("--output",.inl "dest"),("--set-rpath",.inr "x".toUTF8)],files:=#[source]}
  let o : Options := {outputPath:=some "dest"}
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
  let some t ← IO.ofExcept (pathNameSource b) | throw (IO.userError "target roles")
  IO.println s!"request={normalize t.meaning == setMeaning s.meaning "x".toUTF8 false} policies={policies s == policies t} validates={(validateBytes b).isOk} full={repr ((pathOrNeededBytes a o src b).map (fun pair=>pair.1 == b))} narrow={repr ((pathBytes a o src b).map (fun pair =>pair.1 == b))} completeOccurrence={repr ((PathOccurrences.check src s "x".toUTF8 false b).map (fun out=>out==b))}"
