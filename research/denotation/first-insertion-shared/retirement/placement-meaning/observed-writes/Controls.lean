import CallbackPublic
open Editor Header Dynamic CallbackSource
#eval show IO Unit from do
  let some top ← IO.getEnv "FIXTURES" | throw <| IO.userError "missing fixtures"
  let d := System.FilePath.mk top
  let path := ("/lib/" ++ String.ofList (List.replicate 200 'r')).toUTF8
  for name in ["canonical","alias","neighbor","filesz"] do
    let src ← IO.FS.readBinFile (d/name)
    let subs ← IO.ofExcept (enrolled src)
    for suffix in ["-out",".alt"] do
      if ← (d/(name++suffix)).pathExists then
        let out ← IO.FS.readBinFile (d/(name++suffix))
        IO.println s!"{name} {suffix} {← IO.ofExcept (keepsReaders src (.source out) subs)}"
    if name == "alias" then
      let r ← IO.ofExcept (acquire src path 29)
      let out := emit (r.base src) r.writes
      let pos := r.next-r.page+296
      let val := out[pos]!
      let ws : Writes := [(pos,⟨#[val+1]⟩),(pos,⟨#[val]⟩)]
      let restored := View.schedule out ws
      let intermediate := View.schedule out [ws.head!]
      let prior ← IO.ofExcept (keepsReaders src intermediate subs)
      let final ← IO.ofExcept (keepsReaders src restored subs)
      unless !prior && final && !preserves out [⟨pos,1⟩] ws do throw <| IO.userError "restoration"
      IO.println s!"restore {pos} {val} {prior} {final}"
  let src ← IO.FS.readBinFile (d/"stock")
  let copy ← IO.FS.readBinFile (d/"file-backed-bss")
  let (_,ps) ← IO.ofExcept (Section.rows src true)
  let (_,fresh) ← IO.ofExcept (Section.rows copy true)
  let some p := ps.find? (fun p => p.kind == 1 && p.extent > p.file.len && p.file.covers ⟨0x940,16⟩) | throw <| IO.userError "data LOAD"
  let a : Area := ⟨p.va+p.file.len,1⟩
  let some load := fresh.find? (fun l => l.kind == 1 && l.va == p.va) | throw <| IO.userError "copied LOAD"
  let i := load.file.pos+p.file.len
  let count := load.file.len-p.file.len
  let changed := View.schedule copy [(i,⟨#[1]⟩)]
  let same := keepsInitial (.source src) (.source copy) ps fresh 4096 [a]
  let different := keepsInitial (.source src) changed ps fresh 4096 [a]
  unless count>0 && same && !different do throw <| IO.userError s!"backing {count} {same} {different}"
  IO.println s!"BSS {a.pos} {i} {count} {same} {different}"
