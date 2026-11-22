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
  let [file] := args | throw (IO.userError "expected file")
  let b ← IO.FS.readBinFile file
  let (ws,expected,_) ← IO.ofExcept (trial b)
  let (span,bytes)::rest := ws | throw (IO.userError "no requested write")
  let split := (⟨span.pos,4⟩,bytes.extract 0 4)::(⟨span.pos+4,4⟩,bytes.extract 4 8)::rest
  unless emit b split == expected do throw (IO.userError "different bytes")
  IO.println s!"split gives same output: {repr ((NeededWord.qualify b split 200 456).map fun _ => ())}"
