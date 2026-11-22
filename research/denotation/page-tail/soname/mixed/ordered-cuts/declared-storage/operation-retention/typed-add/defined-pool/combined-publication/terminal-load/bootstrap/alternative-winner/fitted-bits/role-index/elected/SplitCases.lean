import Election
open Patchelf Elf ClassView StoredNeeded IndexedNames
def main (args : List String) : IO UInt32 := do
  let [filename,operation] := args | return 2
  let src ← IO.FS.readBinFile filename
  let raw := "x".toUTF8
  let tag := 15
  let path (p : Nat) : Span × ByteArray := (⟨p+69,2⟩,raw.push 0)
  let v ← IO.ofExcept (view src)
  let set (p k : Nat) : Span × ByteArray := (⟨p,8⟩,encode v.format 8 k)
  let ws := [set (0x20000+16) tag] ++ (if operation == "one-tag" then [] else [set (0x30000+16) tag]) ++
    [path 0xa00] ++ (if operation == "one-pool" then [] else [path 0x249f0]) ++
    (if operation == "other-index" then [set (0x30000+8) 32] else []) ++
    (if operation == "stop" then [set (0x30000+15*16) 21] else []) ++
    (if operation == "other-name" then [(⟨0x249f0+31,1⟩,"Y".toUTF8)] else [])
  let q ← IO.ofExcept (elected src ws raw tag)
  let out := emit src ws
  let some after ← IO.ofExcept (pathNameSource out) | return 3
  let showRole (r : PathNameRole) := r.strings.map (fun (t,b) => (t,b.bind String.fromUTF8?))
  IO.println s!"{q.roster.map fun w => (w.1,w.2.length)} linked {after.linked.map showRole} mapped {after.worlds.head!.2.map showRole}"
  return 0
