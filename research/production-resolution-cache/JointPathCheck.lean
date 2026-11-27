import SharedPath

open Editor.ResolutionNote SharedRealization

def main (args : List String) : IO Unit := do
  let [input,dir,mode] := args | throw (IO.userError "expected a package, output directory and first fit")
  let src ← IO.FS.readBinFile input
  let root : System.FilePath := dir
  let name := "$ORIGIN/z".toUTF8
  let advances := mode == "advance"
  for stay in [false,true] do
    let tag := if stay then "stay" else "advance"
    let some mid := offer? src [] .named stay | throw (IO.userError s!"{tag} erasure refused")
    unless OccurrenceErase.remaining src == some (state mid.out) do throw (IO.userError "erasure")
    IO.FS.writeBinFile (root / (tag ++ "-erased.so")) mid.out
    let out := SharedPath.candidate? src name false .named [] stay
    unless out.isSome == (stay || advances) do throw (IO.userError s!"unexpected {tag} fit")
    if let some f := out then
      unless OccurrenceErase.remaining src == some (state f.val) do throw (IO.userError "publication")
      IO.FS.writeBinFile (root / (tag ++ ".so")) f.val
  let earlier := (derive? src).bind (fun c => (SharedPath.fit? c name false).map Subtype.val)
  let elected := (SharedPath.set? src name).map Subtype.val
  let expected ← IO.FS.readBinFile (root / (if advances then "advance.so" else "stay.so"))
  unless earlier.isSome == advances && elected == some expected do throw (IO.userError "whole-choice disagreement")
  IO.FS.writeBinFile (root / "selected.so") expected
