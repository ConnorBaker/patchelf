import Patchelf.Elf.NeededSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
private def pairs := [("libchoice.so".toUTF8,"VER_2".toUTF8)]

private def suffixSample (src : ByteArray) (dir : System.FilePath) : IO Unit := do
  let .ok renamed := foreignReplaceWithSpelling src pairs 4096 | throw (IO.userError "rename refused")
  let cmd := "$ORIGIN/a".toUTF8
  let direct := emit renamed [(⟨4125,1⟩,"a".toUTF8),(⟨20509,1⟩,"a".toUTF8)]
  let separate := emit renamed [(⟨4125,1⟩,"a".toUTF8),(⟨0x6f60,4⟩,⟨#[31,0,0,0]⟩),
      (⟨0x501f,10⟩,cmd.push 0)]
  for (label,b) in [("direct",direct),("separate",separate)] do
    let .ok (some old) := MappedRequirements.elect src | throw (IO.userError "old role")
    let .ok (some fresh) := MappedRequirements.elect b | throw (IO.userError "new role")
    IO.println s!"{label} paths={(checkSetStringRoles src b cmd 29 pairs).isOk} objects={old.objectData == fresh.objectData} roles={MappedRequirements.rolesMeaning old.view.format old.roles pairs == MappedRequirements.rolesMeaning fresh.view.format fresh.roles []}"
    IO.FS.writeBinFile (dir/label) b
  let .ok v := view src | throw (IO.userError "view")
  let .ok (some old) := MappedRequirements.elect src | throw (IO.userError "roles")
  let origins := old.roles.map (·.origin)
  for (label,pos,data) in [("linked",4125,"a".toUTF8),("mapped",20509,"a".toUTF8),
      ("equal",20509,"b".toUTF8),("new",0x501f,cmd.push 0)] do
    let span : Span := ⟨pos,data.size⟩
    let .ok reads := spellingWindow v src origins span | throw (IO.userError (label++" window"))
    IO.println s!"{label} reads={reads.length} containsName={reads.contains ⟨20509,2⟩} licensed={(spellBytes src [(span,data)] reads).isOk}"

def main (args : List String) : IO Unit := do suffixSample (← IO.FS.readBinFile args[0]!) args[1]!
