import RefuseRetained
import Patchelf.Elf.Parser
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def main (args : List String) : IO Unit := do
  let [source,target] := args | throw (IO.userError "expected SOURCE TARGET")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile target
  let qs : Apps.Request := [⟨67108848,16⟩,⟨67108864,16⟩]
  let old ← IO.ofExcept (Apps.observe src qs)
  let new ← IO.ofExcept (Apps.observe dst qs)
  unless old==new do throw (IO.userError "split observations changed")
  IO.println ("same full observation",old==new)
  for b in [src,dst] do
    match parse b with
    | .ok _ => IO.println "parse succeeds with IsValid certificate"
    | .error _ => throw (IO.userError "parse refuses")
    match Apps.origins b qs with
    | .ok worlds => IO.println (worlds.map fun (x : Nat × List Span) => (x.1,x.2.map fun (a : Span) => (a.pos,a.len)))
    | .error err => IO.println ("origins",err)
    IO.println ("raw Q",NixReference.query b "wm71mgcaygrmf7nh2fhxysdr5d8nd0m3".toUTF8)

  let key := "wm71mgcaygrmf7nh2fhxysdr5d8nd0m3".toUTF8
  let split ← IO.ofExcept (Apps.obstruction src qs key)
  let full ← IO.ofExcept (Apps.obstruction src [⟨67108848,32⟩] key)
  if split.isSome then throw (IO.userError "unexpected split obstruction")
  unless full.isSome do throw (IO.userError "missing whole obstruction")
  unless NixReference.query src key do throw (IO.userError "source key missing")
  if NixReference.query dst key then throw (IO.userError "target key remains")
  unless old.length==5 do throw (IO.userError "missing page world")
  IO.println ("split source obstruction",split.isSome)
  IO.println ("whole source obstruction",full.isSome)
  match Apps.observe dst [⟨67108848,32⟩] with
  | .ok _ => throw (IO.userError "whole target observation unexpectedly succeeds")
  | .error _ => IO.println "whole target observation refuses separated backing"
