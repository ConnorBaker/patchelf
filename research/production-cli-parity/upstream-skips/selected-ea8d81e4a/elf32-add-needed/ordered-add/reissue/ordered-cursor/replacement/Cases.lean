import ReplaceSource
open Patchelf Elf CLI ClassView StoredNeeded
#eval show IO Unit from do
 for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2"] do
  let src ← IO.FS.readBinFile n
  for newName in ["libbar.so","libfoo.so"] do
   let r := ReplaceSource.prepare src "libfoo.so".toUTF8 newName.toUTF8
   match r with
   | .error e => IO.println s!"{n} {newName} declined: {e}"
   | .ok s =>
     let file := emit src (s.extra++s.primary.words)
     let expected ← if newName=="libbar.so" then IO.FS.readBinFile (n++"-replace") else pure src
     IO.println s!"{n} {newName}: {file==expected} stored words {s.primary.words.length} fixed words {s.extra.length} imports {s.packets.length}"
