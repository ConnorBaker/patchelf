import Snapshot
import Editor.ResolutionCache

open Editor Editor.ResolutionSearch

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one ELF")
  let src ← IO.FS.readBinFile file
  let some ns ← IO.ofExcept (Dynamic.namedNames? src) | throw (IO.userError "no original dynamic names")
  let d ← IO.ofExcept (resolve (m := Id) (fun _ => true) (fun _ => false) ns)
  let viewed ← IO.ofExcept (ResolutionNote.inspect src)
  unless (directories ns).all (fun dir => dir[0]? != some 47 || dir.data.contains 36) do
    throw (IO.userError "non-deferred search component")
  unless viewed == ⟨some (some d),[d]⟩ do throw (IO.userError "original notes differ")
  let _ ← IO.ofExcept (Header.check src)
  IO.println s!"source qualifies: {ns.length} named rows, {d.size} descriptor bytes"
