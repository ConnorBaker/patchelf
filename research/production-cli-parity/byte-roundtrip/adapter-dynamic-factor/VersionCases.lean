import Patchelf.Elf.OpToElfFactor
open Patchelf.Elf Patchelf.Elf.Adapter

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the AMD64 versioned executable")
  let parsed ← IO.ofExcept ((parse (← IO.FS.readBinFile path)).mapError reprStr)
  let e := parsed.elf
  let some vi := e.verneedIdx | throw (IO.userError "missing VERNEED")
  let some di := e.dynamicIdx | throw (IO.userError "missing DYNAMIC")
  let some raw := e.verneedRaw | throw (IO.userError "missing version bytes")
  let entries := Decode.decodeVerneedChain raw 0 (raw.size / 16)
  if entries.isEmpty then throw (IO.userError "empty version chain")
  let metadata : VerneedSection := ⟨entries⟩
  for marker in [0x51, 0x52] do
    let bytes := raw.push marker
    let template := e.updateSectionContent vi (.raw Layout.ShType.SHT_GNU_VERNEED (by decide) bytes)
    let output := applyVerneed (template.updateSectionContent di (.dynamic #[])) (some metadata)
    let other := (applyVerneed template (some metadata)).updateSectionContent di (.dynamic #[])
    if output.verneedRaw != some bytes || other.verneedRaw != some bytes ||
       output.dynamic.map Array.size != some 0 || other.dynamic.map Array.size != some 0 then
      throw (IO.userError "lost template byte or DYNAMIC write")
    IO.println s!"VERNEED={vi} DYNAMIC={di} records={entries.size} originalBytes={raw.size} retained={marker}"
