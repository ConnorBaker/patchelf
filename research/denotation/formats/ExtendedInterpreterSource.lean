import HeaderRolesSource
open HeaderRoles Editor Header ElfTheory

/-- A supplied file suffix on the private-provider comparison. Acquire subscribers and
    qualify the LOAD on the original. Its zero extension gives the finite writer capacity. -/
def atEOF? (src name : ByteArray) : Option ByteArray := do
  let o ← Removal.original? src true
  let held ← Removal.subscribers? src o.root o.rows [⟨0,src.size⟩]
  let notes ← ((ResolutionNote.carrierAreas src.size).run.run src).toOption
  let readers := held ++ notes
  let size := name.size+1
  let capacity := src ++ ⟨Array.replicate size 0⟩
  (List.range o.root.programs.size).findSome? fun i => do
    let loc ← ExtendedLoad.offer? src o.root.programs i src.size size
    guard (loc.retainsEOF readers)
    let t ← prepare capacity (some name) none true (some ⟨i,src.size,readers⟩)
    let ws ← t.choose capacity
    let out := emit capacity ws
    guard (preserves src readers ws && decide (ResolutionNote.state src = ResolutionNote.state out))
    return out

/-- Read the actual original-source hypotheses at each elected nominal LOAD
    spelling. Also test the independent mapped NOTE obligation on that source. -/
def main (args : List String) : IO Unit := do
  if let [file,name,dest] := args then
    let src ← IO.FS.readBinFile file
    let some out := atEOF? src name.toUTF8 | throw (IO.userError "no admissible supplied suffix")
    IO.FS.writeBinFile dest out
    return
  let [file,name] := args | throw (IO.userError "source pathname")
  let src ← IO.FS.readBinFile file
  let b := name.toUTF8
  let notes ← IO.ofExcept ((ResolutionNote.carrierAreas src.size).run.run src)
  for base in extensions src b do
    let free := firstFree (unionAreas (notes++base.retained)) base.pos 1 (b.size+1)
    for (pos,held) in [(base.pos,base.retained),(free,notes++base.retained)] do
      let e := {base with pos := pos, retained := held}
      let ws := do
        let t ← prepare src (some b) none true (some e)
        let (p,w,_) ← t.pointer
        let l ← t.ps[e.index]?
        guard (l.kind == 1 && l.info &&& 4 != 0 && p.file.pos == pos && w == b && l.file.covers ⟨pos,w.size+1⟩)
        t.offer src pos (l.va+(pos-l.file.pos))
      let intact := ws.any (fun writes => decide (ResolutionNote.state src = ResolutionNote.state (View.schedule src writes)))
      IO.println s!"{pos} {ws.isSome} {intact}"
