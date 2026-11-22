import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "directory")
  for name in ["none","moved","generic","fixed","missaddr","wrongbytes"] do
    let b ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".src")
    let pe ← IO.ofExcept ((parse b).mapError parseErrorMessage)
    let incoming ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".candidate")
    let a : FlagArgs := {values := [("--set-rpath",.inr "/x".toUTF8)]}
    let o : Options := {}
    let raw := "/x".toUTF8
    let src ← IO.ofExcept (pathNameSource b)
    let expected ← IO.ofExcept <| src.mapM (fun s => PathOccurrences.goal b s raw false)
    let reads := pathProgramReads b pe.elf
    let erase := ByteArray.mk (Array.replicate 5 0)
    let roster := reads.map fun r => (r.index, r.role == .opaque, r.conflicts 67240 erase, r.mapping.get == .mapped)
    let ready := pathOrNeededBytes a o b incoming
    let reparsed := parse incoming
    let trial := (preparePathPlacement a o b pe.elf (prepareSet a o b) true incoming).map fun x => x.1 == incoming
    let old := movedPublication? a o b pe.elf raw
    let kept := do
      let parsed ← reparsed.mapError parseErrorMessage
      let same ← restorePathProgramReadsIn reads parsed.elf incoming
      return same == incoming
    let actual := ClassView.rebackPath b raw false
    IO.println s!"{name} roles={src.isSome} wanted={expected.isSome} valid={(validateBytes incoming).isOk} reads={repr roster} previous={repr (old.map (·.isOk))} oldFrame={repr kept} pre={repr (ready.map (·.1 == incoming))} anchored={repr trial} writer={repr (actual.map (· == incoming))}"
