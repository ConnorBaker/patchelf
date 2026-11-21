import SlotPackage
open Patchelf Elf CLI ClassView OrderedAdd CursorProvider

def main (args : List String) : IO Unit := do
  let [file, name, dest] := args | throw (IO.userError "expected input, new spelling and output")
  let src ← IO.FS.readBinFile file
  let some q := dependencyCursor src | throw (IO.userError "missing original cursor")
  let code ← runFlags ["--replace-needed", "libfoo.so", name, "--output", dest, file]
  let out ← IO.FS.readBinFile dest
  let result := fromOriginal src "libfoo.so".toUTF8 name.toUTF8 q
  if code == 0 then
    let readings ← IO.ofExcept (dependencyReadings out q)
    let predicted ← IO.ofExcept result
    unless predicted.val == out && readings.length == 4 && readings.all (fun xs =>
      xs == ["libbar.so".toUTF8, name.toUTF8, "libc.so.6".toUTF8]) do
      throw (IO.userError "ordinary publication differs from the requested list or certified bytes")
  else
    unless out == "SENTINEL".toUTF8 && !result.isOk do throw (IO.userError "unexpected write")
  IO.println s!"{code} {result.isOk}"
