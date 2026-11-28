import ElfTheory.FirstPathPublication
open ElfTheory

private def originalPlan? (src path : ByteArray) := do
  let (o,pool) ← FirstPath.original? src path
  let size := pool.file.len+path.size+1
  [false,true].findSome? fun inFile => (List.range o.root.programs.size).findSome? fun i => do
    let base ← FirstPath.position? o pool size i [] inFile
    let fromPos := fun pos => do
      let loc ← ExtendedLoad.offer? src o.root.programs i pos size
      let p ← FirstPath.bind? src path o pool loc []
      guard (p.permitted && p.certificate?.isSome)
      return p
    fromPos base <|> (if inFile then none else (FirstPath.shifted? src o.root pool base).bind fromPos)

def main (args : List String) : IO Unit := do
  let [request,input,mode] := args | throw (IO.userError "REQUEST_FILE SOURCE ordinary/exchanged/shifted/miss")
  let path ← IO.FS.readBinFile request
  let src ← IO.FS.readBinFile input
  let derived := originalPlan? src path
  let ordinary := FirstPath.set? src path
  unless (Addition.setPath? src path false).isNone && derived.map FirstPath.Plan.output == ordinary do
    throw (IO.userError "source or earlier public branch differs")
  if mode == "miss" && ordinary.isNone then return
  let some p := derived | throw (IO.userError "source qualification refused")
  let base := FirstPath.position? p.original p.pool p.payload.size p.ordinal [] false
  unless FirstPath.set? p.output path == some p.output && (mode == "shifted") == (base != some p.pos) &&
      (mode == "exchanged") == p.exchange && ["shifted","exchanged","ordinary"].contains mode do
    throw (IO.userError "unexpected grant, row selection or repeat")
  IO.println (repr (p.ordinal,base,p.pos,p.exchange,p.registered.val))
