import Staged
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [original,changed] := args | throw (IO.userError "EMPTY-REL ONE-REL")
  let src ← IO.FS.readBinFile original
  let stage ← IO.FS.readBinFile changed
  let v ← IO.ofExcept (view src)
  let plan ← IO.ofExcept (cacheErasure src)
  let _ ← IO.ofExcept (EmptyRelocation.qualify src v plan.val 37)
  let out ← IO.ofExcept (eraseDedicatedCacheAfter src stage)
  let w ← IO.ofExcept (view out)
  let sh := fun k => w.format.field out w.format.sectionTable (w.shBase 37) k
  unless sh .fileSize = 8 && sh .info = 0 do throw (IO.userError "lower readback")
  let .error why := Patchelf.CLI.cacheRemovalPublication src stage (fun _ => .error "alternative") true |
    throw (IO.userError "unexpected publication")
  unless why == "cached dependency removal changes an independent source read" do throw (IO.userError why)
  IO.println s!"source qualifier passed; isolated erase produced size {sh .fileSize}, sh_info {sh .info}; publication refused: {why}"
