import TemporaryRows
import ScheduleEq
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd CursorProvider
#eval show IO Unit from do
 for file in ["data/add-needed-anchor.2","data/add-needed-anchor-stripped.2"] do
  let src ← IO.FS.readBinFile file
  let some q := dependencyCursor src | throw <| IO.userError "no cursor"
  let name := "foo".toUTF8
  let old := "libfoo.so".toUTF8
  let stage ← IO.ofExcept (addBeforeDynamic src name 4096 ((sourceAnchor src).map fun _ => .first))
  match TemporaryStorage.compact stage old name q with
  | .error why => IO.println s!"{file} declined {why}"
  | .ok out =>
    let actual ← IO.FS.readBinFile (file++".missing-normal")
    IO.println s!"{file} certified compaction {out.val.size} exact {out.val==actual}"
