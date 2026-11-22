import Original
open Patchelf Elf NeededSpellingProof

def main (args : List String) : IO Unit := do
  let ids := [(25,47),(25,50)]
  let linked := ("libother.so".toUTF8,"libother.so:x".toUTF8)
  let one := args.head? == some "--one"
  let pairs := if one then [linked] else [("libboth.so".toUTF8,"libboth.so:x".toUTF8),linked]
  for file in (if one then args.drop 1 else args) do
    let src ← IO.FS.readBinFile file
    match fromOriginal src pairs ids with
    | .error why => IO.println s!"{System.FilePath.fileName file}: refused: {why}"
    | .ok p =>
      have _ := p.changedRead
      IO.println s!"{System.FilePath.fileName file}: index {p.index}, sections {p.wire.before.elf.sections.size} -> {p.wire.after.elf.sections.size}, validated, paired decoded, objects reopened, cache absent"
