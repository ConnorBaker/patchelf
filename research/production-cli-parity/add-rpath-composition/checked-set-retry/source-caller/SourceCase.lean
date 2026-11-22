import OriginalCaller
open Patchelf Elf CLI ClassView MappedPathSet AddPublication

def differences (a b : ByteArray) := (List.range a.size).filter fun i => a[i]? != b[i]?

def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let dest := file ++ ".public"
    let req := "x".toUTF8
    let opt : Options := {outputPath:=some dest}
    let before := "sentinel".toUTF8
    IO.FS.writeBinFile dest before
    let result ← (flagFile (addArgs req dest file) opt ⟨file⟩).toBaseIO
    let emitted ← IO.FS.readBinFile dest
    let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original roles")
    let text := "$ORIGIN:x".toUTF8
    let indexOnly ← IO.ofExcept (fromPool src text roles)
    let proposed := indexOnly.val
    let set := setArgs text dest file
    let cleaned ← IO.ofExcept (finish src roles text false proposed)
    IO.println s!"{file} index={differences src proposed} cleaned={differences proposed cleaned} rawPublishable={(pathOrNeededBytes set opt src proposed).isOk} cleanPublishable={(pathOrNeededBytes set opt src cleaned).isOk}"
    match original src req file dest with
    | .error why =>
      let .error e := result | throw (IO.userError "negative public command succeeded")
      unless emitted == before do throw (IO.userError "negative touched destination")
      IO.println s!"original: {why}; ordinary: {e}; sentinel preserved"
    | .ok ⟨pe,s,raw,c,_⟩ =>
      let .ok _ := result | throw (IO.userError "positive public command failed")
      let a := addArgs req dest file
      let .error e ← (ordinaryPathBody a opt src false pe).toBaseIO | throw (IO.userError "earlier ADD won")
      let selected := finishStored src s raw c
      unless selected == some cleaned && c == proposed && raw == text do throw (IO.userError "wrong retry")
      let alternateOut ← alternate src raw s pe dest file selected
      let (ready,warning) ← IO.ofExcept (pathOrNeededBytes set opt src alternateOut)
      unless ready == cleaned && ready == emitted && warning.isSome do throw (IO.userError "wrong publication")
      IO.println s!"original: qualified; earlier: {e}; residual=actual; SET warning={warning.isSome}; ordinaryBytes={emitted.size}"
