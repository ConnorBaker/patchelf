import D18FittingRun
open Patchelf.Research.FittingCommand

def main (argv : List String) : IO Unit := do
  let file :: request :: keys := argv | throw (IO.userError "input request [obsolete live]")
  let src ← IO.FS.readBinFile file
  let bytes ← IO.FS.readBinFile request
  let some text := String.fromUTF8? bytes | throw (IO.userError "literal request must be UTF-8")
  let queries ← match keys with
    | [] => pure []
    | [old,live] => pure [(old.toUTF8,live.toUTF8)]
    | _ => throw (IO.userError "expected one pair")
  match directRun src text file "destination" queries with
  | .error msg => IO.println s!"refused {msg}"
  | .ok ⟨_,q,_⟩ =>
    IO.println s!"public runFlags slot {q.slot.span.pos}+{q.slot.span.len}, cap {q.slot.stop}, protected {q.slot.reads.length}, reference pairs {queries.length}"
