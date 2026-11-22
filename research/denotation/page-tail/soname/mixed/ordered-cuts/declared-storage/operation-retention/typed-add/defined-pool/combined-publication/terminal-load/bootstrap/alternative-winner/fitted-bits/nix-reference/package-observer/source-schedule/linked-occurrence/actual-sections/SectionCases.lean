import StoredSections
import FreeCell
open Patchelf Elf ClassView StoredNeeded MappedPathSet SourceWindow

private def showSection (src raw : ByteArray) (ws : Words) (label : String) : IO Unit := do
  let v ← IO.ofExcept (view src)
  let out := StoredSections.fromOriginal src ws raw v v.format
  let note := match out with | .ok p => s!"OK groups={p.val.1.2.size} paths={p.val.2.1.size}" | .error e => e
  IO.println s!"{label} {note}"

def sectionControls (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let raw := "$ORIGIN/new".toUTF8
    let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
    let p ← IO.ofExcept (prepare src s 29 true false)
    let some (_,ws) ← IO.ofExcept (planPathIndices p.format src raw p.sites (fun _ => true) p.fixed p.reads) | throw (IO.userError "missing stored index")
    let label := file.splitOn "/" |>.getLast!
    showSection src raw ws (label++" template")
    let (v,ls) ← IO.ofExcept (mapped src)
    let va := if label == "separated.so" || label == "overlap.so" then 482 else 456
    let a ← IO.ofExcept (v.runtimeOrigin (some ls) src (va-31) 63)
    let pos := a.pos+31
    let out := emit src ws
    let j : Fin out.size ← if h : pos < out.size then pure ⟨pos,h⟩ else throw (IO.userError "bad cell")
    let mask := if label=="all32.so" || label=="overlap.so" then 0 else 191
    if let some b := preferred out key j src[pos]! mask then showSection src raw (cell pos b::ws) (label++" cleanup")
    if let some tab := v.sections.toList.find? (·.kind == 11) then
      showSection src raw (cell (tab.file.pos+24) 255::ws) (label++" st_name")
      showSection src raw (cell (tab.file.pos+24+16) 17::ws) (label++" st_size")
      if label=="separated.so" then
        let some pool := v.sections[tab.link]? | throw (IO.userError "missing linked pool")
        let spot := pool.file.pos+20
        let duplicate := src.extract 0 spot ++ raw.push 0 ++ src.extract (spot+raw.size+1) src.size
        let sp := StringTable.mk (pool.file.bytes duplicate)
        unless sp.lookup 1 == some raw && sp.lookup 20 == some raw do throw (IO.userError "missing duplicate spellings")
        let words := PathIndex.words p.format (p.sites.toList.map (fun site => (site,20))) ++ p.fixed
        showSection duplicate raw words "duplicate spellings at 1 and 20, scheduled 20"

#eval show IO Unit from do
  let some files ← IO.getEnv "ELF_STORED_SECTION_INPUTS" | throw (IO.userError "missing four original inputs")
  sectionControls (files.splitOn "\n")
