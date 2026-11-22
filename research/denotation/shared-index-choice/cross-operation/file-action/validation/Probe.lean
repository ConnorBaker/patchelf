import WordSource
import Patchelf.Elf.PackageObjectReads
open Patchelf Elf ClassView StoredNeeded

def opts : List Names := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
def trial (src : ByteArray) : Except String (Words × ByteArray × Bool) := do
  let r ← packageObjectReads src [(25,47),(25,50)]
  let ((((f,sites),_),ss)) ← (requirements src.size).run src
  let ⟨as,_⟩ ← assign src opts f (r.frame ++ ss) sites
  let ws := writes sites as
  let out := emit src ws
  let (old,aux) ← interpret src
  let (fresh,aux2) ← interpret out
  let effect := old.map (action opts) == fresh && aux == aux2
  return (ws,out,effect)

def main (args : List String) : IO Unit := do
  for p in args do
    let src ← IO.FS.readBinFile p
    match trial src with
    | .error why => IO.println s!"{p} role election failed: {why}"
    | .ok (ws,out,effect) =>
      let delta := ws.map fun w => (w.1.pos,w.1.len)
      let result := (NeededWord.qualify src ws 200 456).map fun _ => ()
      IO.println s!"{p} candidate={repr delta} effect={effect} sourceQualification={repr result} outputDefault={repr ((validateBytes out).mapError (·.message))}"
