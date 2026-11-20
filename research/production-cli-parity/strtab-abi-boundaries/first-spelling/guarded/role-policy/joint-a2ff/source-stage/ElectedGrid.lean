import Elected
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
        let v := electedView t
        let ns := v.names
        let size := (v.sections[ns]?.map (·.file.len)).getD 0
        let rowsOK := v.sections.all fun s => s.kind == 8 || s.file.within (encodedFileSize t)
        let namesOK := v.sections.zipIdx.all fun (s,i) => i == 0 || s.name == 0 || (ns != 0 && s.name < size)
        let header := headerOK t && little.header.size ≤ t.header.write.size &&
          (headerWord t .kind == 2 || headerWord t .kind == 3) && ns < t.sections.size &&
          headerWord t .version == 1 && headerWord t .ehsize == little.header.size
        let expected := view (encodeEditWith none e edited (some b))
        let eq := expected.toOption == some v
        IO.println s!"{file} {n} fitting={mask.isNone && layoutAlreadyValid t && decide t.spliceRegionsDisjoint} header={header} rowWindows={rowsOK} names={namesOK} actualViewMatches={eq}"
