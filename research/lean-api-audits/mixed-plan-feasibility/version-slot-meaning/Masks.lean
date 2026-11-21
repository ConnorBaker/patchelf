import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.MappedRequirements Patchelf.Elf.NeededReplacement
def desc (s : Source) := s.roles.map fun r => r.symbols.table?.map (·.indices.data.toList)
def projection (src text : ByteArray) : Except String String := do
  let pairs := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
  let some s ← elect src | throw "no election"
  let ws ← mixedPathPlan src text pairs s
  let out := emit src ws
  let some t ← elect out | throw "no final election"
  let mut spells := #[]
  for (span,b) in ws do
    if b == text.push 0 then spells := spells.push span.pos
  let outcome := match mixedPathSpelling src text pairs with | .ok _ => "ok" | .error e => e
  return s!"{desc s} {desc t} same={rolesMeaning s.view.format s.roles pairs == rolesMeaning t.view.format t.roles []} writes={spells} {outcome}"
#eval show IO Unit from do
  for name in (← IO.getEnv "MASKS").get!.splitOn "," do
    let text ← IO.FS.readBinFile ("masks/"++(if name=="lowbits" then "lowtext" else if name.endsWith "-request" then "slottext" else "text"))
    let src ← IO.FS.readBinFile ("masks/"++name)
    IO.println s!"{name} {repr (projection src text)}"
