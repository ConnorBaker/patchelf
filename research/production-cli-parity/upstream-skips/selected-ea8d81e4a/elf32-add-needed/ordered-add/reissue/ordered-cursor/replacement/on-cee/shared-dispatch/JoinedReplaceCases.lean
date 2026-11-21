import CombinedPublication
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd CursorProvider
def main (files : List String) : IO Unit := do
 for file in files do
  let src ← IO.FS.readBinFile file
  let expected ← IO.FS.readBinFile (file++"-replace")
  let some q := dependencyCursor src | throw <| IO.userError "original cursor missing"
  for (a,b) in [("libfoo.so","libbar.so"),("libbar.so","libbar.so"),("missing.so","libbar.so"),("libc.so.6","libbar.so")] do
   match fromOriginal src a.toUTF8 b.toUTF8 q with
   | .ok out =>
     unless a=="libfoo.so" && out.val==expected && out.val != src do throw <| IO.userError "unexpected certified bytes"
     IO.FS.writeBinFile (file++".certified") out.val
     IO.println s!"{file}: {a} -> {b}: certified {out.val.size} bytes"
   | .error msg =>
     if a=="libfoo.so" then throw <| IO.userError msg
     IO.println s!"{file}: {a} -> {b}: {msg}"
