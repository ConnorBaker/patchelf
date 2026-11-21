import Patchelf.Elf.OpToElfFactor
open Patchelf.Elf Patchelf.Elf.Adapter

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the GNU-linked PPC64LE executable")
  let parsed ← IO.ofExcept ((parse (← IO.FS.readBinFile path)).mapError reprStr)
  let e := parsed.elf
  let some di := e.dynamicIdx | throw (IO.userError "missing DYNAMIC")
  let some ip := e.interpIdx | throw (IO.userError "missing INTERP")
  let some ds := e.sections[di]? | throw (IO.userError "bad DYNAMIC")
  let some ins := e.sections[ip]? | throw (IO.userError "bad INTERP")
  let aliasFile := {e with sections :=
    (e.sections.set! ip {ins with name := ds.name}).set! di {ds with name := ins.name}}
  for (label,file,expect) in [("original",e,true),("renamed",aliasFile,false)] do
    if file.dynamicIdx != some di || (file.interpIdx == some di) == expect then
      throw (IO.userError "unexpected section selection")
    let input := file.updateSectionContent di (.dynamic #[])
    let path := some (InterpSection.ofString "/loader")
    let left := applyInterp input path
    let right := (applyInterp file path).updateSectionContent di (.dynamic #[])
    let seen := left.dynamic.isSome
    if seen != expect || right.dynamic.map Array.size != some 0 then throw (IO.userError "order mismatch")
    IO.println s!"{label}: dynamic={di} interp={file.interpIdx} write-then-interp dynamic={seen}; interp-then-write dynamic=true"
