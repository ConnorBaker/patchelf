import SlotSupport
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd CursorProvider
def main (files : List String) : IO Unit := do
 for file in files do
  let src ← IO.FS.readBinFile file
  let expected ← IO.FS.readBinFile (file++"-replace")
  for fromName in ["libfoo.so","libbar.so","missing.so"] do
   let old := fromName.toUTF8
   let name := "libbar.so".toUTF8
   let val := do
    let some q := dependencyCursor src | throw "no cursor"
    let (ws,_) ← schedule src q (.request [] [] [(old,name)])
    let r ← narrowed src ws
    let _ ← assess src old name q r.val
    return (ws.length,emit src ws==expected,emit src ws==src)
   IO.println s!"{file} {fromName}: {repr val}"
