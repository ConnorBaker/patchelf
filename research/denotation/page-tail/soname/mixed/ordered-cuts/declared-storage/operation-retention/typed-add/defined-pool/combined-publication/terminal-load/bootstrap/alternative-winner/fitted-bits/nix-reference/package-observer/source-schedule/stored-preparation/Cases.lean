import OriginalPreparation
import FreeCell
open Patchelf Elf ClassView StoredNeeded MappedPathSet SourceWindow CLI
deriving instance BEq for LoadPages, Except

private def observation (src : ByteArray) (s : PathNameSource) (name : String) (ws : Words) : IO Unit := do
  let receipt := StoredPreflight.acquire src ws s
  let status := match receipt with | .ok _ => "OK" | .error m => m
  let text := "$ORIGIN/new".toUTF8
  let original := StoredPreflight.fromOriginal src text ws
  let qualified := match original with | .ok _ => "OK" | .error msg => msg
  let out := emit src ws
  let direct := pathOrNeededBytes (args text "destination" "original") {} src out
  let claimed := match direct with | .ok (b, warning) => if b == out && warning == some out then "OK" else "other pair" | .error msg => msg
  let selectors := (pathNameSource out).map fun optional => optional.any fun (t : PathNameSource) =>
    t.view == s.view && t.linked.map (·.extent) == s.linked.map (·.extent) && StoredPreflight.roster t == StoredPreflight.roster s
  IO.println s!"{name} assignments={ws.length} resource={status} original={qualified} observed.roster={reprStr selectors} observed.operation={claimed}"

def resourceCases (args : List String) : IO Unit := do
  for arg in args do
    let src ← IO.FS.readBinFile arg
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing registered roles")
    let sep := arg.endsWith "separated.so" || arg.endsWith "overlap.so"
    let va := if sep then 482 else 456
    let text := "$ORIGIN/new".toUTF8
    let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
    let versioned := s.view.sections.any (·.kind == 0x6ffffffe)
    IO.println s!"file={arg.splitOn "/" |>.getLast!} versioned={versioned}"
    if versioned then
      observation src s "unchanged" []
      continue
    let p ← IO.ofExcept (prepare src s 29 true text.isEmpty)
    let some (_,ws) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads) |
      throw (IO.userError "missing stored spelling")
    observation src s "template" ws
    let (v,ls) ← IO.ofExcept (mapped src)
    let a ← IO.ofExcept (v.runtimeOrigin (some ls) src (va-31) 63)
    let pos := a.pos+31
    let out := emit src ws
    let j : Fin out.size ← if h : pos < out.size then pure ⟨pos,h⟩ else throw (IO.userError "bad cell")
    let mask := if arg.endsWith "all32.so" || arg.endsWith "overlap.so" then 0 else 191
    if let some b := preferred out key j src[pos]! mask then observation src s ("cleanup-" ++ toString b) (cell pos b :: ws)
    if let some tab := s.view.sections.toList.find? (·.kind == 11) then
      observation src s "forced-edit-in-symbol-table" (cell tab.file.pos 255 :: ws)

#eval show IO Unit from do
  let some paths ← IO.getEnv "ELF_STORED_SOURCE_PATHS" | throw (IO.userError "missing input paths")
  resourceCases (paths.splitOn "\n")
