import VersionFrames

open Patchelf.Elf ClassView PathVersionNeeds CacheFitImage

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected ELF file")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no path roles")
  let meaning ← IO.ofExcept (atSource src s)
  let imports ← IO.ofExcept (importsAt src s meaning)
  let mut roles := 0
  for (_, rs) in s.worlds do
    for r in rs do
      let counts ← IO.ofExcept (s.view.runtimeNameCounts64 src r.layers r.rows)
      unless !(r.rows.any (fun e => e.1 == 0x6ffffff0)) && r.uses.isEmpty && counts.jmprel > 0 do
        throw (IO.userError "expected a PLT symbol bound and no version-selected uses")
      let _ ← IO.ofExcept (rawStep src s.view r [])
      match stepFrom src [] s.view r [] with
      | .ok _ => throw (IO.userError "source-planner behavior changed")
      | .error e => unless e == "expected one ambiguous VERSYM" do throw (IO.userError e)
      roles := roles + 1
  unless roles > 0 && imports.all (fun world => world.2.all Array.isEmpty) do
    throw (IO.userError "unexpected imported binding observation")
  IO.println s!"{roles} mapped roles: PLT bound > 0, empty versioned import lists, rawStep succeeds, stepFrom refuses the absent VERSYM"
