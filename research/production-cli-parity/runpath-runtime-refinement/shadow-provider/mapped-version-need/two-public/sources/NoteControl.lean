import NoteFrameCapture
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let file :: edits := args | throw (IO.userError "source [pos:value ...]")
  let src ← IO.FS.readBinFile file
  let ws ← IO.ofExcept (edits.mapM (m := Except String) fun s => do
    let [p,x] := s.splitOn ":" | throw "expected pos:value"
    let some p := p.toNat? | throw "invalid position"
    let some x := x.toNat? | throw "invalid index"
    return ((⟨p,4⟩ : Span), encode ⟨false,false⟩ 4 x))
  let eq ← IO.ofExcept (NoteSelectors.capture src ws)
  IO.println (repr (eq.val.map fun (page,roles) => (page,roles.map fun (groups : RetainedNotes) => groups.map List.length)))
