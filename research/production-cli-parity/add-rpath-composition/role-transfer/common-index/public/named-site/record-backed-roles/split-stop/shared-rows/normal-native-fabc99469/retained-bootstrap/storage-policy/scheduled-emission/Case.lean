import Anchored
open Patchelf Elf ClassView StoredNeeded EarlierRoot BootstrapPrefix

def main (args : List String) : IO Unit := do
  let [orig,want,mode] := args | throw (IO.userError "original, expected, first/repeat")
  let src ← IO.FS.readBinFile orig
  let expected ← IO.FS.readBinFile want
  let text := if mode=="first" then "$ORIGIN/../lib" else "$ORIGIN/../lib:$ORIGIN/plugins"
  let q ← IO.ofExcept (offer src text.toUTF8)
  unless (emit src q.ws)==expected do throw (IO.userError "different chosen file")
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let roots : List Span := if mode=="first" then [⟨dyn.addr,dyn.file.len⟩]
    else [⟨0x3fe18,416⟩,⟨dyn.addr,dyn.file.len⟩]
  for (page,roles) in q.uses do
    for j in [:roles.length] do
      for tab in roots do
        let _ ← IO.ofExcept (q.retain page j tab)
  IO.println (q.ws.length,q.uses.length,roots.length,expected.size)
