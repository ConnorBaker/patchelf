import FixedRead
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded OriginalComparison.ForceCLI

def main (args : List String) : IO Unit := do
  let [file,text,mode,dest] := args | throw (IO.userError "original, request, mode, native output")
  let src ← IO.FS.readBinFile file
  let native ← IO.FS.readBinFile dest
  let force := mode == "forced"
  let ⟨f,_⟩ ← IO.ofExcept (originalCommand src text dest file force)
  let cells := f.plan.words.flatMap fun (s,b) => (List.range b.size).map (s.pos+·)
  let some equal := cells.find? (fun p => native[p]? == src[p]?) | throw (IO.userError "no equal written cell")
  let some different := cells.find? (fun p => native[p]? != src[p]?) | throw (IO.userError "no changed written cell")
  let cases : List (String × List Span × Bool) := [
    ("header and equal overlapping assignment", [⟨0,4⟩,⟨equal,1⟩],true),
    ("changed assignment", [⟨different,1⟩], false),
    ("empty at EOF", [⟨src.size,0⟩], true),
    ("empty past EOF", [⟨src.size+1,0⟩], false)]
  for (name, spans, expected) in cases do
    let answer := ApplicationRead.watched src text dest file force spans
    let actual := spans.all (fun s => s.pos+s.len ≤ src.size && s.pos+s.len ≤ native.size && s.bytes src == s.bytes native)
    unless actual == expected && actual == answer.isOk do throw (IO.userError name)
    if let .ok obtained := answer then
      unless obtained.val == native do throw (IO.userError "whole native output differs")
    IO.println s!"{name}: {actual}"
  IO.println s!"equal at {equal}, changed at {different}, source length {src.size}"
