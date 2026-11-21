import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def status (x : Except String α) := match x with | .ok _ => "ok" | .error e => e
def main (args : List String) : IO Unit := do
  let [file,txt,defOut,forcedOut] := args | throw (IO.userError "input request and two normal outputs")
  let src ← IO.FS.readBinFile file
  let text := txt.toUTF8
  let v ← IO.ofExcept (view src)
  let refs ← IO.ofExcept (v.dynamicStrings src)
  IO.println ("stored-read",status (StoredRunpath.read src),"capacity",status (StoredRunpath.setWithCapacity v src text),"same",StoredRunpath.samePath src text)
  for (force,target) in [(false,defOut),(true,forcedOut)] do
    let tag := if force then 15 else 29
    let slot := replaceSlot src text force 4096 none true
    let append := appendedPath refs tag text
    let prior := (do
      if !append then throw "append predicate false"
      let b ← insertDynamicString src text tag false none 4096 false true
      retainedPathStorage v (← view b) src b
      return b : Except String ByteArray)
    let clean ← IO.ofExcept (mipsPathSource v src false)
    let grown := insertDynamicString clean text tag false none 4096 false true (mipsPath := true)
    let result := setClassPath src text force none 4096 false
    let native ← IO.FS.readBinFile target
    let .ok out := result | throw (IO.userError (status result))
    unless out==native do throw (IO.userError "class and CLI outputs differ")
    IO.println (tag,status slot,append,status prior,status grown,src != clean,grown.toOption==some out,out.size)
