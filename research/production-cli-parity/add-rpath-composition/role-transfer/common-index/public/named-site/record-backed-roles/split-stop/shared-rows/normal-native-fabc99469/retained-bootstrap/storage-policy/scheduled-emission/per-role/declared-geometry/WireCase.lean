import PrefixValidity
import TypedFile
import ProjectionOnce
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd

def main (args : List String) : IO Unit := do
  let [input,component,target] := args | throw (IO.userError "source component comparison-file")
  let src ← IO.FS.readBinFile input
  let old ← IO.ofExcept (PrefixAdd.original src component.toUTF8 "unused-output" input)
  let m ← IO.ofExcept (typed old.q)
  let bytes := emit src old.q.ws
  if target=="refused" then IO.FS.writeBinFile "proposal" bytes
  else unless bytes == (← IO.FS.readBinFile target) do throw (IO.userError "different complete proposal")
  let g := m.geometry old.parsed
  let names := namedFile old m
  let ⟨n⟩ ← IO.ofExcept names
  IO.println s!"source-derived typed validity and names=true, projected geometry={repr ((m.once n.isValid).map (fun _ => true))}"
  let check := fun b => reprStr ((validateBytes b).mapError (·.message))
  IO.println s!"source/target parse={((parse src).isOk,(parse bytes).isOk)}, wire={check src} / {check bytes}, original geometry={repr (g.map (fun _ => true))}"
