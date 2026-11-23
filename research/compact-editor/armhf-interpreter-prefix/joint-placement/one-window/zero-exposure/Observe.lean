import Covered
open Editor.Header
deriving instance BEq for Entry

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let source ← IO.FS.readBinFile (dir++"/original")
  let (_,ps) ← IO.ofExcept (table source (source.extract 0 64) true)
  let demands : List Area := [⟨0x8048020,1⟩,⟨0x804802c,2⟩,⟨0x804965c,1⟩]
  let old := fileReaders ps demands
  unless old.map (fun a => (a.pos,a.len)) == [(32,1),(44,2)] do throw (IO.userError "unexpected original projections")
  -- The source proof separates an unobserved byte from declared BSS and from the third subscriber.
  for (name,gap) in [("declared-only",4),("subscribers",5),("full-page",2472)] do
    let n := 288+gap+27+74+3709
    let flags := [0x8049658,0x804965c,0x804965d].map fun va => (qualify source va 1336 n 1624 gap).isOk
    unless flags == [true,gap ≥ 5,gap ≥ 6] do throw (IO.userError "unexpected source qualification")
    IO.println s!"{name}: source zero births {flags}"
  for name in ["original","raw-exposure","declared-only","subscribers","full-page","subscribers-with-dirty-bss","four-source","four-narrow","three-mid","three-final","four-mid","four-final"] do
    if !(← System.FilePath.pathExists (dir++"/"++name)) then continue
    let src ← IO.FS.readBinFile (dir++"/"++name)
    let (_,rows) ← IO.ofExcept (table src (src.extract 0 64) true)
    let start ← if name.startsWith "four-" then IO.FS.readBinFile (dir++"/four-source") else pure source
    let (_,oldRows) ← IO.ofExcept (table start (start.extract 0 64) true)
    let wants := demands ++ (if name.startsWith "four-" then [⟨0x804865c,1⟩] else [])
    let held := fileReaders oldRows wants
    let files := (fileReaders rows wants).map fun a => (a.pos,a.len)
    let bytes := [0x8049658,0x8049659,0x804965a,0x804965b,0x804965c,0x804965d].map fun a => loaded? rows 4096 a src
    let fixed := held.all fun a => a.bytes src == a.bytes start
    unless fixed == (name != "four-narrow") do throw (IO.userError "a retained file span changed")
    if name.endsWith "-mid" || name.endsWith "-final" then
      let q ← IO.ofExcept (qualify start 0x804965c 9528 (if name.endsWith "-mid" then 2787 else 10639) 9816 2472)
      let p := q.headers.2[q.i]
      let size := if name.endsWith "-mid" then 2787 else 10639
      let move (x : Entry) := if p.file.covers x.file && x.va == p.va+(x.file.pos-p.file.pos)
        then {x.file with pos := x.file.pos+8192} else x.file
      let predicted := {p with file := ⟨9528,size⟩,extent := size}
      unless rows.extract q.i == #[predicted] ++ (q.headers.2.extract (q.i.val+1)).map (fun r=>{r with file:=move r}) do
        throw (IO.userError "different elected LOAD or following PHT rows")
      unless q.i.val == 3 && files == [(32,1),(44,2)] ++ (if name.startsWith "four-" then [(1628,1)] else []) ++ [(9820,1)] do throw (IO.userError "wrong rebound origin")
    let routed := filePagesWith rows 4096 (fun flags => flags &&& 4 != 0) 1628 0x804965c 1
    IO.println s!"{name}: original physical spans intact={fixed}, file route at 0x804965c={routed}, file spans={files}, bytes={bytes}"
