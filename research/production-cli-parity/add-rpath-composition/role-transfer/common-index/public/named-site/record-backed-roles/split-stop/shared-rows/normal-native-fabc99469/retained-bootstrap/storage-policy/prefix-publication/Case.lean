import PrefixOriginal
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
def main (args : List String) : IO Unit := do
  let [i,operand,mode,result] := args | throw (IO.userError "source component mode expected")
  let src ← IO.FS.readBinFile i
  let arg := operand.toUTF8
  let dest := "unused-output"
  match PrefixAdd.original src arg dest i with
  | .error why =>
    unless mode=="refuse" && result==why do throw (IO.userError why)
    IO.println why
  | .ok s =>
    let raw := emit src s.q.ws
    let p ← IO.ofExcept ((parse raw).mapError parseErrorMessage)
    if mode == "invalid" then
      for b in [src,raw] do
        match validateBytes b with
        | .error e => unless e.message==result do throw (IO.userError e.message)
        | .ok () => throw (IO.userError "unexpected validation")
      IO.println result
      return
    if mode=="repaired" then
      unless (validateBytes src).isOk == false do throw (IO.userError "original overlap missing")
    else IO.ofExcept ((validateBytes src).mapError (·.message))
    IO.ofExcept ((validateBytes raw).mapError (·.message))
    unless (← IO.ofExcept (Run.dynStrings p.elf .runpath))==[s.text] &&
      (← IO.ofExcept (Run.dynStrings p.elf .rpath)).isEmpty do throw (IO.userError "named path")
    for tag in [DynTag.needed,.soname] do
      unless (← IO.ofExcept (Run.dynStrings s.parsed.elf tag))==(← IO.ofExcept (Run.dynStrings p.elf tag)) do
        throw (IO.userError "retained names")
    let old ← IO.ofExcept (runtimeRelocations src)
    let new ← IO.ofExcept (runtimeRelocations raw)
    let rel := retainRuntimeRelocations src raw
    if mode=="emit" || mode=="repaired" then
      IO.ofExcept rel
      unless raw==(← IO.FS.readBinFile result) do throw (IO.userError "different public output")
    else if mode=="rel" then
      unless (match rel with | .error e => e==result | .ok _ => false) do throw (IO.userError "relocation result")
    else throw (IO.userError "unexpected qualification")
    IO.println (String.fromUTF8! s.text,s.r.refs.length,s.q.ws.length,old.2.map (·.records.size),new.2.map (·.records.size),rel)
