import ElfTheory.FirstPathPublication
import ElfTheory.PairExtent
open ElfTheory ElfTheory.FirstPath Editor.Header
def main (args : List String) : IO Unit := do
  let requested := "/lib/ld-linux-aarch64.so.1".toUTF8
  let wire := requested.push 0
  for file in args do
    let src ← IO.FS.readBinFile file
    for (path,overlap) in [("/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8, false),("/foo:/lib/ld-linux-aarch64.so.1".toUTF8, true)] do
      let some (o,pool) := original? src path | continue
      let width := pool.file.len + path.size+1
      let i := if overlap then width-wire.size else width
      let size := max width (i+wire.size)
      for idx in [:o.root.programs.size] do
        let some pos := ExtendedLoad.start? src o.root.programs idx pool.alignment size | continue
        let some loc := ExtendedLoad.offer? src o.root.programs idx pos size | continue
        let some v := channel? o pool requested loc.programs (pos+i) (loc.va+i) (some i) | continue
        let q := candidate? o pool path [] idx (some v)
        if let some ⟨p,_⟩ := q then
          IO.println s!"{file} overlap {overlap}, got {p.output.size}, DT_STRSZ {width}, LOAD through {size}, source {p.certificate?.isSome}, requested {ElfPairExtent.reads p.output requested}"
          IO.FS.writeBinFile ((file.splitOn "/").getLast!++(if overlap then ".overlap" else ".adjacent")) p.output
        else IO.println s!"{file} overlap {overlap}, refused"
