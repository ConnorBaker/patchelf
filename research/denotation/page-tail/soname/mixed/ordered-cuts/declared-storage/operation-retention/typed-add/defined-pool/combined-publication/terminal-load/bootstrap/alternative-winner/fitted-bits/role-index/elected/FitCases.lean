import FitNames
open Patchelf Elf ClassView StoredNeeded CLI MappedPathSet IndexedNames
def main (args : List String) : IO UInt32 := do
  let [filename,request,tagTxt] := args | return 2
  let src ← IO.FS.readBinFile filename
  let raw := if request == "counted" then ByteArray.mk #[120,0,121] else request.toUTF8
  let tag := tagTxt.toNat!
  let q ← IO.ofExcept (fit src raw [] tag)
  let out := emit src q.words
  let some final ← IO.ofExcept (pathNameSource out) | return 3
  let showRole (r : PathNameRole) := r.strings.map (fun (t,b) => (t,b.bind String.fromUTF8?))
  IO.println s!"{out.size} {q.names.roster.map fun w => (w.1,w.2.length)} {final.linked.map showRole} {final.worlds.head!.2.map showRole}"
  return 0
