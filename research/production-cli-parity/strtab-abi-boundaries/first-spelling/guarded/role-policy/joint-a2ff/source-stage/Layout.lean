import FirstBoundary
open Patchelf.Elf Patchelf.CLI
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
        let idx := e.dynstrIdx.getD 0
        let pos := fun (x : ElfFile) => x.sections[idx]?.map (·.offset.val)
        IO.println s!"{file} {n} extend={grown.isSome} cover={covered.isSome} mask={mask.isSome} sep={decide t.spliceRegionsDisjoint} width={f.dynstr.all (fun ds => ds.bytes.size < UInt64.size)} layout={layoutAlreadyValid t} oldOff={pos e} plannedOff={pos t}"
