open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one ELF argument")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no path source")
  let mut count := 0
  for (_,rs) in s.worlds do
    for r in rs do
      let es ← IO.ofExcept (demandRows s.view src r.layers r.rows r.pool)
      for e in es do
        let p : Span := ⟨0,r.pool.size⟩
        let _ ← IO.ofExcept (FitRights.nameSource src s.view r p e e.address 4)
        let fake := {e with providerIndex := r.pool.size+1, occurrences := (e.occurrences.1,[])}
        match FitRights.nameSource src s.view r p fake fake.address 4 with
        | .error "different designated name" => pure ()
        | _ => throw (IO.userError "forged row accepted or wrong diagnostic")
        count := count+1
  unless count > 0 do throw (IO.userError "no version providers")
  IO.println s!"actual={count} forgedRejected={count}"
