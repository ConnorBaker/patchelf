import RuntimeGOT
open ElfDenotation Growth NameOnly.RuntimeCore

def main (args : List String) : IO Unit := do
  for input in args do
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    match RuntimeGOT.observe source with
    | .error e => throw (IO.userError e)
    | .ok obs =>
      let dyn := obs.programs.filter (fun p => p.kind.val == 2)
      IO.println s!"input={input};size={source.size};dynamic={dyn.map (fun p => (p.address.val,p.offset.val,p.fileSize.val))};rows={obs.rows.length};pltgot={repr obs.got}"
