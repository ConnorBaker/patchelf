import Patchelf.Elf.Adapter
open Patchelf.Elf

def main (args : List String) : IO Unit := do
  for file in args do
    let raw ← IO.FS.readBinFile file
    let vn : VerneedSection := ⟨Decode.decodeVerneedChain raw 0 (raw.size / 16)⟩
    unless Adapter.writeVerneedInto vn raw == raw do throw <| IO.userError s!"roundtrip failed: {file}"
    let replacement := vn.entries.map fun v => {v with vn_file := v.vn_file + 1}
    let out := Adapter.writeVerneedInto (VerneedSection.mk replacement) raw
    let decoded := Decode.decodeVerneedChain out 0 (out.size / 16)
    unless writeArray Verneed.write decoded == writeArray Verneed.write replacement do
      throw <| IO.userError s!"changed decode failed: {file}"
    IO.FS.writeBinFile (file ++ ".out") out
    IO.println s!"PASS {file}: {vn.entries.size} parents, {raw.size} bytes"
