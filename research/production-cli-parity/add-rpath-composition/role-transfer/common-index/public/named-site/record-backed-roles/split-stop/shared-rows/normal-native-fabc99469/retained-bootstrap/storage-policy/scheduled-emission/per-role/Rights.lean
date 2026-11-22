import Patchelf.CLI.Flags
open Patchelf Elf ClassView BootstrapPrefix

def main (xs : List String) : IO Unit := do
  let [a,b] := xs | throw (IO.userError "original, output")
  let src ← IO.FS.readBinFile a
  let final ← IO.FS.readBinFile b
  let areas ← IO.ofExcept (oldAreas src)
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let some after ← IO.ofExcept (pathNameSource final) | throw (IO.userError "no roles")
  IO.println s!"eligibility={eligible src}; worlds-routing={(← IO.ofExcept (routing src))==(← IO.ofExcept (routing final))}"
  for window in (areas ++ [Span.mk 0x1fee8 1, Span.mk 0x1fee9 1]) do
    let s ← IO.ofExcept (observed src [window])
    let t ← IO.ofExcept (observed final [window])
    IO.println (window.pos,window.len,s.map (fun x=> (x.1,x.2.length)), s==t)
  for (r,t) in ((before.linked++before.worlds.flatMap Prod.snd).zip (after.linked++after.worlds.flatMap Prod.snd)) do
    IO.println (r.strings.filterMap (fun p => if pathTag p.1 then p.2.map String.fromUTF8! else none),
      t.strings.filterMap (fun p => if pathTag p.1 then p.2.map String.fromUTF8! else none))
