import FullFit
import CacheOS
import CacheObjectCheck
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [file,request,dest] := args | throw (IO.userError "file, request, expected normal output")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let some ⟨_,q⟩ := fullOutput src text "out" #[file] | throw (IO.userError "full original resources absent")
  let some _ := OS.qualify q | throw (IO.userError "OS-specific retained payload is unavailable")
  unless q.b.rt.isSome do throw (IO.userError "no selected runtime note")
  let _ ← IO.ofExcept (q.fit.map (fun t => t.val.worlds.length))
  let result := emit (emit src q.b.x.val) q.a.f.plan.words
  let expected ← IO.FS.readBinFile dest
  if result != expected then throw (IO.userError "normal output differs")
  IO.println s!"ordinaryPathOutput source certificate; output size {result.size}; exact native bytes"
