import JointGrowthSource

open Editor Editor.Header ElfTheory JointGrowth

def receipts (src wire path : ByteArray) : Option (List Bool) := do
  let (old,_) ← FirstPath.original? src path
  let t ← HeaderRoles.prepare src (some wire) (some true)
  return (origins t).map fun origin => (do
    let ws ← t.offer src origin.1 origin.2
    let mid := emit src ws
    let (o,pool) ← FirstPath.original? mid path
    guard (o.rows == old.rows && o.tables == old.tables && o.lines == old.lines &&
      LoadMapping.agrees old.root.programs o.root.programs && decide (ResolutionNote.state src = ResolutionNote.state mid))
    let held : List Area := [⟨origin.2,wire.size+1⟩]
    let n := pool.file.len+path.size+1
    (List.range o.root.programs.size).findSome? fun i => do
      let off ← FirstPath.position? o pool n i held false
      let loc ← ExtendedLoad.offer? mid o.root.programs i off n
      let p ← FirstPath.bind? mid path o pool loc held
      guard (p.permitted && p.certificate?.isSome && license old ws p)
      return ()).isSome

def main (args : List String) : IO UInt32 := do
  let [file,name,rpath] := args | return 2
  let observed := receipts (← IO.FS.readBinFile file) (← IO.FS.readBinFile name) (← IO.FS.readBinFile rpath)
  IO.println (reprStr observed)
  return if observed == some [false,true] then 0 else 1
