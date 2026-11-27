import Source

open Editor Editor.Header Editor.Interpreter

private def four (src path : ByteArray) : Bool :=
  [named src,printName src,runtime src,mappedName src].all (·.toOption == some path)

def main (args : List String) : IO Unit := do
  if let "official" :: files := args then
    for input in files do
      let src ← IO.FS.readBinFile input
      unless (Retained.Four.certificate? src "/x".toUTF8).isSome do
        throw (IO.userError s!"original did not qualify: {input}")
    IO.println s!"{files.length} official inputs yielded four-reader certificates for /x"
    return
  let input :: name :: output :: positions := args | throw (IO.userError "expected original, name, destination and optional original file offsets")
  let some offsets := positions.mapM String.toNat? | throw (IO.userError "invalid original file offset")
  let src ← IO.FS.readBinFile input
  let path := name.toUTF8
  let some t := (rows src true).toOption | throw (IO.userError "programs")
  let some p := (firstInterp t).toOption | throw (IO.userError "PT_INTERP")
  let f := format src
  let width := Area.mk (p.base+f.rowSize true) f.width
  let slack := Area.mk (p.file.pos+path.size+1) 1
  let held := [width,slack] ++ offsets.map (Area.mk · 1)
  unless (Retained.Four.certificate? src path held).isSome do throw (IO.userError "independent source certificate declined")
  let some out := Retained.edit? src path held | throw (IO.userError "source declined")
  let some s := (site src).toOption | throw (IO.userError "named section")
  let raw := path.push 0
  let expected := emit src [(s.entry.file.pos,raw),f.putWord s.entry.base (f.rowSize false) raw.size]
  unless out == expected do throw (IO.userError "changed extra file bytes")
  unless four out path && t.1.bytes out == t.1.bytes src && held.all (fun a => a.bytes out == a.bytes src) do
    throw (IO.userError "fresh reads or enrolled bytes differ")
  unless (Retained.edit? src path [p.file]).isNone do throw (IO.userError "ignored conflicting owner")
  unless Retained.set? out path held == some out do throw (IO.userError "identity changed file")
  let next := set out path
  let old := set src path
  IO.println s!"old-set {old.toOption.map (fun b => (four b path,(f.read b width.pos width.len).toOption,slack.bytes b))}; repeat {next.toOption.isSome}; strict-repeat {(Retained.edit? out path held).isSome}; identity byte-equal true; retained PH {p.file.len}; slack {slack.bytes out}"
  if let .ok b := old then IO.FS.writeBinFile (output++".old") b
  IO.FS.writeBinFile output out
