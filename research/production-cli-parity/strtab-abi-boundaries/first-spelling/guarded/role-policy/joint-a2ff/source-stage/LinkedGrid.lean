import Linked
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
        let some ns := t.sections[v.names]? | throw <| IO.userError "names"
        let spelling := fun (r : ClassView.Section) => (StringTable.mk ns.writeContent).lookup r.name
        let owned := fun name => v.sections.findIdx? fun r => spelling r == some (String.toUTF8 name)
        let some di := owned ".dynamic" | throw <| IO.userError "dyn"
        let some pi := owned ".dynstr" | throw <| IO.userError "pool"
        let some dyn := t.sections[di]? | throw <| IO.userError "dyn index"
        let some pool := t.sections[pi]? | throw <| IO.userError "pool index"
        let some dr := v.sections[di]? | throw <| IO.userError "dyn record"
        let some pr := v.sections[pi]? | throw <| IO.userError "pool record"
        let aligned := dr.file.len % v.format.dynamic.size == 0
        let count := dr.file.len/v.format.dynamic.size
        let active := (List.range count).takeWhile (fun i => (rowWords v.format dyn.writeContent i).1 != 0)
        let activeRows_ := (active.map (rowWords v.format dyn.writeContent)).toArray
        let expected := refStrings pool.writeContent activeRows_
        let out := encodeEditWith none e edited (some b)
        let fresh := (view out).bind (fun w => w.dynamicStrings out)
        let coords := fun (s : Patchelf.Elf.Section) (r : ClassView.Section) =>
          r.file.pos == s.offset.val && r.file.len == s.encodedSize
        let bound := dr.kind == 6 && pr.kind == 3 && dr.link == pi
        let backed := coords ns ((v.sections[v.names]?).getD pr) && coords dyn dr && coords pool pr
        IO.println s!"{file} {n} fitting={mask.isNone && layoutAlreadyValid t && decide t.spliceRegionsDisjoint} bound={bound} backed={backed} aligned={aligned} stops={decide (active.length < count)} planRequested={expected.toOption == some #[(29,path)]} freshRequested={fresh.toOption == some #[(29,path)]}"
