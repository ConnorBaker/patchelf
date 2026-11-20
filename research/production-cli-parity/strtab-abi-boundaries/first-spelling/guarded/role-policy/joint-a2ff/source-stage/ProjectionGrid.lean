import Projected
open FirstStage Patchelf.Elf.ClassView
open Patchelf.Elf Patchelf.CLI
def headerOK (e : ElfFile) : Bool :=
  let f := Format.mk true false
  let read := f.field e.header.write f.header 0
  (identify e.header.write).toOption == some f &&
    read .phoff == e.header.phoff.val && read .shoff == e.header.shoff.val &&
    read .phnum == e.phdrs.size && read .shnum == e.sections.size &&
    read .phentsize == Layout.phdrSize && read .shentsize == Layout.shdrSize

def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let .ok p := parse b | throw <| IO.userError "parse"
    let e := p.elf
    let .ok v := Adapter.ofElfFile e | throw <| IO.userError "adapter"
    if h : v.dynamic.isSome then
      for n in [1,16,512,65535] do
        let path := ByteArray.mk (Array.replicate n 120)
        let edited := Adapter.toElfFile e (replacePathBytes b e v false path h none)
        let grown := PoolGrowth.extend? e edited
        let base := grown.getD edited
        let covered := coverDynamicGrowth? b e base
        let f := covered.getD base
        let t := syncDtStrszInFile f
        let mask := lostMappings e f
        IO.println s!"{file} {n} stableLayout={mask.isNone && layoutAlreadyValid t} header={headerOK t} table={(projected t).isOk} sections={((projected t).toOption.map (fun w => w.sections.size))}"
