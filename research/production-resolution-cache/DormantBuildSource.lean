import ElfTheory.CacheBuild
import ElfTheory.NoteOccurrence
open Editor Editor.ResolutionNote ElfTheory.CacheBuild
def main (args : List String) : IO Unit := do
  if let ["--padding",old,padded] := args then
    let src ← IO.FS.readBinFile old
    let out ← IO.FS.readBinFile padded
    let (_,ps) ← IO.ofExcept (Editor.Section.rows src true)
    let ⟨some (some d),[mapped]⟩ ← IO.ofExcept (inspect out) | throw (IO.userError "unreadable recipe")
    let desired := Dormant.target ps d (encode (Editor.Header.format src) d)
    unless mapped == d && OccurrenceErase.remaining out == some (state src) && state out != desired do
      throw (IO.userError "padding no longer distinguishes the two original meanings")
    IO.println "erasure recovers the original and the opaque canonical record differs"
    return
  let name :: more := args | throw (IO.userError "expected input and optional output")
  let src ← IO.FS.readBinFile name
  let some searched ← IO.ofExcept (names src) | throw (IO.userError "missing original names")
  let desc ← IO.ofExcept (← ResolutionSearch.descriptor searched)
  let source := Dormant.Source.search? src desc
  match source, more with
  | some s,[path] =>
    unless s.licensed src && s.capacity src desc do throw (IO.userError "original claim refused")
    let out ← IO.FS.readBinFile path
    unless s.output src == out do throw (IO.userError "source predicted different submitted bytes")
    IO.println s!"original source permits the complete output; {s.reads src |>.length} NOTE/directory inputs and {s.plan.held.length} original reads"
  | _,[] =>
    unless source.all (fun s => !s.capacity src desc) do throw (IO.userError "unexpected source admission")
    IO.println "no source capacity"
  | _,_ => throw (IO.userError "missing complete source")
