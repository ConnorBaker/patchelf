import Publication
open Patchelf Elf ClassView StoredNeeded MappedPathSet SourceWindow CLI

private def result (x : Except String α) := match x with | .ok _ => "ok" | .error e => e
private def case' (src text : ByteArray) (s : PathNameSource) (name : String) (ws : Words) : IO Unit := do
  let geometry := StoredDispatch.resolve src ws text
  let timing := (← IO.getEnv "ELF_STORED_TIMING").isSome
  let start ← IO.monoMsNow
  let cert := StoredDispatch.prepare src text ws
  if timing then IO.eprintln s!"{name} original {result cert}"
  let middle ← IO.monoMsNow
  let out := emit src ws
  let direct := pathOrNeededBytes (args text "destination" "original") {} src out
  if timing then IO.eprintln s!"{name} public {result direct}"
  let stop ← IO.monoMsNow
  if timing then IO.eprintln s!"{name} originalMs={middle-start} publicMs={stop-middle}"
  let pair := match direct with
    | .ok (a,b) => if a == out && b == some out then "ok" else "different file or warning"
    | .error e => e
  IO.println s!"{name} rows={s.linked.size}/{s.worlds.length}/{(s.worlds.map (·.2.length)).sum} words={ws.length} election={result geometry} fromOriginal={result cert} direct={pair}"

def joinedCases (inputs : List String) : IO Unit := do
  let text := "$ORIGIN/new".toUTF8
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  for path in inputs do
    let src ← IO.FS.readBinFile path
    let name := (System.FilePath.mk path).fileName.get!
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "original has no paths")
    let va := if name=="separated.so" || name=="overlap.so" then 482 else 456
    let mask : UInt8 := if name=="all32.so" || name=="overlap.so" then 0 else 191
    let p ← IO.ofExcept (MappedPathSet.prepare src s 29 true text.isEmpty)
    let some (_,ws) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads) |
      throw (IO.userError "missing stored spelling")
    case' src text s (name++" template") ws
    let planned := SourceWindow.planned src text key va mask
    let qualified := StoredDispatch.qualified src text key va mask
    IO.println s!"{name} scheduled={result planned} qualified={result qualified}"
    if let .ok q := qualified then
      if let some dir ← IO.getEnv "ELF_QUALIFIED_OUTPUT" then IO.FS.writeBinFile (System.FilePath.mk dir / name) q.val
    if let .ok k := planned then case' src text s (name++" cleanup") k.val.2
    if name == "last31.so" then
      let some sym := s.view.sections.find? (·.kind==11) | throw (IO.userError "missing DYNSYM")
      let pos := sym.file.pos + s.view.format.symbol.size
      case' src text s (name++" st-name") (cell pos (src[pos]!+1)::ws)
      case' src text s (name++" st-size") (cell (pos+16) 7::ws)
    if name == "overlap.so" then IO.println s!"{name} mask191={result (StoredDispatch.qualified src text key va 191)}"

#eval show IO Unit from do
  let some paths ← IO.getEnv "ELF_STORED_SOURCE_PATHS" | throw (IO.userError "missing input paths")
  joinedCases (paths.splitOn "\n")
