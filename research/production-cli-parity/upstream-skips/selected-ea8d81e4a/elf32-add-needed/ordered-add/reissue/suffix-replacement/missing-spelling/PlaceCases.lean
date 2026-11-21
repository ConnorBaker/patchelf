import TemporaryPlacement
import ScheduleEq
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd CursorProvider
#eval show IO Unit from do
 for file in ["data/add-needed-anchor.2","data/add-needed-anchor-stripped.2"] do
  let src ← IO.FS.readBinFile file
  let some q := dependencyCursor src | throw <| IO.userError "no cursor"
  let name := "foo".toUTF8
  let old := "libfoo.so".toUTF8
  match TemporaryStorage.place src old name q with
  | .error why => IO.println s!"{file} declined {why}"
  | .ok out =>
    let actual ← IO.FS.readBinFile (file++".missing-normal")
    IO.println s!"{file} certified placement {out.val.size} exact {out.val==actual}"
