import Registered
open Patchelf Elf Encoder OriginalField
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for raw in ["sampled","x","/root/longer/relocated/path","$ORIGIN/../lib/long-directory-name",String.ofList (List.replicate 255 'x'),String.ofList (List.replicate 256 'x'),String.ofList (List.replicate 257 'x')] do
      match fromOriginal src raw.toUTF8 with
      | .error e => IO.println s!"{file} {raw.length}: {e}"
      | .ok c => IO.println s!"{file} {raw.length}: original and encoded word cut={c.cut} reads={repr ((ClassView.MappedPathSet.relativeReads c.area c.reads).eraseDups.map fun r => (r.pos,r.len))} source={repr (src.extract (c.area.pos+120) (c.area.pos+128)).data} placed={repr ((encodeBody c.image).extract (c.area.pos+120) (c.area.pos+128)).data}"
