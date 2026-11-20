import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
private def sample (bs : ByteArray) := observeRuntimeRelocations bs (fun f addr t =>
  (t.role,t.kind,t.records.size,addr,t.records.isEmpty || addr % f.word == 0))
def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "input fixture directory")
  let file (name : String) := IO.FS.readBinFile (System.FilePath.mk folder / name)
  for name in ["absent-both","no-pt-dynamic","zero-dynamic-extent","empty-plt","unaligned-plt",
      "dangling-plt","partial-terminator","complete-terminator","partial-padding","split-padding"] do
    IO.println s!"{name}: {repr (sample (← file name))}"
  for (left,right) in [("aligned-clone","unaligned-identical"),("unaligned-identical","aligned-clone"),
      ("absent-both","no-pt-dynamic"),("dangling-plt","dangling-plt")] do
    let a ← file left
    let b ← file right
    let payload := match runtimeRelocations a,runtimeRelocations b with | .ok x,.ok y => some (x==y) | _,_ => none
    IO.println s!"{left} -> {right}: successfulPayloadEquality={repr payload}; guard={repr (retainRuntimeRelocations a b)}"
