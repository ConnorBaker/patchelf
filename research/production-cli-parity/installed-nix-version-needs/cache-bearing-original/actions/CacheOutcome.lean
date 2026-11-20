import CacheOutput
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [file,request,dest] := args | throw (IO.userError "file, request, expected normal output")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let some ⟨_,q⟩ := fullOutput src text "out" #[file] | throw (IO.userError "full original resources absent")
  let result := emit (emit src q.b.x.val) q.a.f.plan.words
  let expected ← IO.FS.readBinFile dest
  if result != expected then throw (IO.userError "normal output differs")
  IO.println s!"ordinaryPathOutput source certificate; output size {result.size}; exact native bytes"
