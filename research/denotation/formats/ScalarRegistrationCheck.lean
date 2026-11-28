import ElfTheory.FirstPathPublication

open Editor.Header ElfTheory

/-- Source acquisition and its projected-directory certificate, before reading an emitted file. -/
private def source? (src path : ByteArray) := do
  let (o,pool) ← FirstPath.original? src path
  let width := pool.file.len+path.size+1
  [false,true].findSome? fun inFile => (List.range o.root.programs.size).findSome? fun i => do
    let pos ← FirstPath.position? o pool width i [] inFile
    let loc ← ExtendedLoad.offer? src o.root.programs i pos width
    let p ← FirstPath.bind? src path o pool loc []
    guard (p.permitted && p.certificate?.isSome)
    return p

def main (args : List String) : IO Unit := do
  match args with
  | ["projection", before, after] =>
    let src ← IO.FS.readBinFile before
    let some o := Removal.original? src true | throw (IO.userError "original")
    let some f := Removal.original? (← IO.FS.readBinFile after) true | throw (IO.userError "projected directory")
    let old := (FirstPath.registry o.root o.root.programs).run src
    let reassigned := (FirstPath.registry o.root f.root.programs).run src
    unless old == some (o.root.pages.map fun _ => .empty) &&
      reassigned == some (o.root.pages.map fun _ => "G".toUTF8) do throw (IO.userError "different BSS projection")
    IO.println (repr (old.map (List.map ByteArray.data), reassigned.map (List.map ByteArray.data)))
  | [mode, request, original] =>
    let src ← IO.FS.readBinFile original
    let path ← IO.FS.readBinFile request
    let p := source? src path
    let out := FirstPath.set? src path
    unless (Addition.setPath? src path false).isNone && p.map FirstPath.Plan.output == out do
      throw (IO.userError "source and ordinary first RUNPATH differ")
    if mode == "miss" && out.isNone then return
    let some p := p | throw (IO.userError "no certified schedule")
    unless (mode == "exchange" || mode == "ordinary") && p.exchange == (mode == "exchange") &&
      FirstPath.set? p.output path == some p.output do throw (IO.userError "different schedule or repeat")
    IO.println (repr (p.ordinal,p.exchange,p.registered.names.map ByteArray.data))
  | _ => throw (IO.userError "projection ORIGINAL ALTERED | ordinary/exchange/miss REQUEST_FILE ORIGINAL")
