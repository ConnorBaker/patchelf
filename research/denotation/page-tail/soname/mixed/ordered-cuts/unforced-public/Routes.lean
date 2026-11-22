import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI

def main (argv : List String) : IO Unit := do
  let [file,operand,out] := argv | throw (IO.userError "source raw out")
  let src ← IO.FS.readBinFile file
  let raw := operand.toUTF8
  let a : FlagArgs := {values := [("--output", .inl out),("--set-rpath",.inr raw)],files:=#[file]}
  let cfg : Options := {outputPath := some ⟨out⟩}
  let pe ← ordinaryPathInput a src
  let showResult := fun (tag : String) (x : Except String ByteArray) => do
    match x with
    | .error why => IO.println s!"{tag} refused {why}"
    | .ok b =>
      IO.FS.writeBinFile (out++"."++tag) b
      IO.println s!"{tag} output {b.size}; prep={repr ((pathOrNeededBytes a cfg src b).map (fun r => (r.1.size,r.2.isSome)))}"
  IO.println s!"ordinaryPathSet={a.ordinaryPathSet}; movable={(movablePath? a cfg src).isSome}; storedMode={(storedMode? src raw pe.elf false).isSome}"
  let parts := FileTrailer.split src pe.elf
  IO.println s!"body={parts.body.size}; input={src.size}; suffix={src.size-parts.body.size}"
  let ordinaryFirst ← (ordinaryPathBody a cfg src true pe).toBaseIO
  showResult "ordinaryFirst" (ordinaryFirst.mapError toString)
  if let .ok (some s) := pathNameSource src then
    IO.println s!"identity={(MappedPathSet.acceptElected src s s raw false src).isOk}; multipath={PathOccurrences.multiple s}"
    if let .ok body := ordinaryFirst then
      showResult "oldcheck" (PathOccurrences.check src s raw false body)
      showResult "repair" (PathOccurrences.repairVersion src s raw false body)
  for (label,b) in [("whole",src),("split",parts.body)] do
    if let .ok (some s) := pathNameSource b then
      let source := ProgramEditSource.ofInput b pe
      let st : FlagFileState := ⟨source, none,none⟩
      let c := setClassPath b raw false none 4096 false
      let d := do
        let .bytes out ← (flagPathResult cfg st raw).mapError CliError.message | throw "expected search-path bytes"
        return out
      IO.println s!"{label} registered worlds={s.worlds.map Prod.fst}; first-role goal differs={!(MappedPathSet.acceptElected b s s raw false b).isOk}"
      showResult (label++"-classWriter") c
      showResult (label++"-ordinaryWriter") d
      for (nm,writer) in [("class",c),("ordinary",d)] do
        showResult (label++"-"++nm++"-choice") (PathOccurrences.choose b (some s) raw false writer)
        if let .ok y := writer then
          IO.println s!"{label} {nm} worlds match={((pathNameSource y).toOption.join.map (fun t => t.worlds.map Prod.fst))==some (s.worlds.map Prod.fst)}"
  let pref ← (preferredPathOutput a cfg src).toBaseIO
  showResult "preferred" (pref.mapError toString)
  let cls := do
    let evidence ← PathOccurrences.evidence src raw false
    evidence.place src raw false none fun page => setClassPath src raw false none (page.getD 4096) false
  showResult "class" cls
  let ordinary ← (ordinaryPathBody a cfg src false pe).toBaseIO
  showResult "ordinary" (ordinary.mapError toString)
  showResult "separate" (separateOrdinaryPool cfg src pe.elf raw false)
  let sel := movedPublication? a cfg src pe.elf raw
  IO.println s!"move prepared={repr (sel.map (·.map fun r => (r.1.size,r.2.isSome)))}"
  flagFile a cfg ⟨file⟩
