import HeaderRolesSource
open HeaderRoles Editor Header

/-- Read the actual original-source hypotheses at each elected nominal LOAD
    spelling. Also test the independent mapped NOTE obligation on that source. -/
def main (args : List String) : IO Unit := do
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
