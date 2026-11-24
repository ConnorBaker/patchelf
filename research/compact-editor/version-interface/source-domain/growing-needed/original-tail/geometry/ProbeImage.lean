import OriginalImage
open Editor Header Dynamic
open private Image Image.pool Image.strtab Image.load Image.dynamic Image.pointer Image.length Image.active Row.value Image.names image from Editor.Dynamic

private def test (root tag : String) : IO Unit := do
  let d := root++"/"++tag
  let src ← IO.FS.readBinFile (d++"/mid.so")
  let new ← IO.FS.readFile (d++"/new")
  let expected ← IO.FS.readBinFile (d++"/seq.so")
  let old := "librelocanswer.so.1".toUTF8
  let some ⟨(ws,v),_⟩ := TableTransport.originalImage src old new.toUTF8 | throw (IO.userError "source geometry rejected")
  let actual ← IO.ofExcept (image expected)
  let check ← IO.ofExcept (Image.names v)
  let expectedNames ← IO.ofExcept (Image.names actual)
  unless emit src ws == expected && check == expectedNames && (Image.pool v) == (Image.pool actual) &&
    check.contains (1,new.toUTF8) do throw (IO.userError "public dependency or complete bytes differ")
  let orig ← IO.ofExcept (image src)
  let hole := (Image.load orig).file.stop
  let used := src.set! hole 1
  if (TableTransport.originalImage used old new.toUTF8).isSome then throw (IO.userError "occupied original padding qualified")
  IO.println s!"{tag}: {ws.length} stores, source LOAD end {hole}, elected LOAD@(0x{Nat.toDigits 16 (Image.load v).base |> String.ofList}), DT_STRTAB {Row.value (Image.pointer v)}, DT_STRSZ {Row.value (Image.length v)}, {List.length (Image.active v)} active rows, public names and output agree; occupied source padding refused"
#eval show IO Unit from do
  for tag in ["default-fresh","single-fresh"] do test (← IO.getEnv "GROWTH_CASES").get! tag
