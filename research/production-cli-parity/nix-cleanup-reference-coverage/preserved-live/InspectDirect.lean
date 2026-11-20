import D18FittingRun
open Patchelf.Elf Patchelf.Research.FittingCommand

def main (args : List String) : IO Unit := do
  let file :: req :: expected :: keys := args | throw (IO.userError "FILE REQUEST EXPECTED [OLD LIVE]")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readFile req
  let qs ← match keys with
    | [] => pure []
    | [old,live] => pure [(old.toUTF8,live.toUTF8)]
    | _ => throw (IO.userError "provide both numeric query operands")
  match directRun src text file "destination with space" qs with
  | .error msg => IO.println s!"refused {msg}"
  | .ok ⟨_,q,_⟩ =>
    let emitted := StoredNeeded.emit src [(q.slot.span,q.slot.bytes)]
    let expectedBytes ← IO.FS.readBinFile expected
    unless emitted == expectedBytes && emitted != src do throw (IO.userError "normal output differs")
    IO.println s!"admitted exact bytes={emitted.size} references={qs.length}"
