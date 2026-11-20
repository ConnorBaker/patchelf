import VersionStepLaw
open Patchelf.Elf ClassView StoredNeeded CacheFitImage

def main (files : List String) : IO Unit := do
  for f in files do
    let src ← IO.FS.readBinFile f
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source lacks path roles")
    let mut tally := (0,0,0)
    for (_,rs) in s.worlds do
      for r in rs do
        let acc : List Span := [⟨37,4⟩]
        let old := stepFrom src [] s.view r acc
        let next ← IO.ofExcept (stepFromNew src [] s.view r acc)
        let .yield ordered ← IO.ofExcept (rawStep src s.view r acc) | throw (IO.userError "early stop")
        let coords (xs : List Span) := xs.map fun x => (x.pos,x.len)
        unless coords next.val == coords ordered do throw (IO.userError "raw disagreement")
        if r.rows.any (·.1 == 0x6ffffff0) then
          let prior ← IO.ofExcept old
          unless coords prior.val == coords next.val do throw (IO.userError "prior disagreement")
          tally := (tally.1+1,tally.2.1,tally.2.2)
        else
          unless !old.isOk && coords next.val == coords acc do throw (IO.userError "absent-table behavior")
          let counts ← IO.ofExcept (s.view.runtimeNameCounts64 src r.layers r.rows)
          tally := (tally.1,tally.2.1+1,max tally.2.2 counts.jmprel)
    IO.println s!"{f}: (preserved, newly admitted, largest unversioned PLT bound) = {tally}"
