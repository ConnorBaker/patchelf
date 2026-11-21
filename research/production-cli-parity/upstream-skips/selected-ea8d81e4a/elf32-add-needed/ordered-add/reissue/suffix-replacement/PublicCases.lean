import SlotPackage
open Patchelf Elf CLI ClassView OrderedAdd CursorProvider
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let expected ← IO.FS.readBinFile (file++".suffix")
    let some q := dependencyCursor src | throw (IO.userError "missing original cursor")
    for name in ["foo.so","foo","xxlibfoo.so"] do
      match fromOriginal src "libfoo.so".toUTF8 name.toUTF8 q with
      | .ok r =>
        unless name=="foo.so" && r.val==expected do throw (IO.userError "different public result")
        IO.println s!"{file} {name}: certified flagFile publication {r.val.size} bytes"
      | .error e =>
        unless name != "foo.so" && e=="dependency spelling unavailable" do throw (IO.userError e)
        IO.println s!"{file} {name}: {e}"
