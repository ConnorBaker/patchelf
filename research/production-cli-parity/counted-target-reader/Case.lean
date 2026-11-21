import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView MappedPathSet

def report (r : Except String ByteArray) (out : ByteArray) : String :=
  match r with
  | .error why => "error " ++ why
  | .ok got => if got == out then "ok (exact output)" else "DIFFERENT"

def main (argv : List String) : IO Unit := do
  let [srcFile, outFile, reqFile] := argv | throw (IO.userError "usage")
  let src ← IO.FS.readBinFile srcFile
  let out ← IO.FS.readBinFile outFile
  let raw ← IO.FS.readBinFile reqFile
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  IO.println ("visible " ++ report (check src roles visible false out true) out)
  IO.println ("counted " ++ report (checkRaw src roles raw false out) out)
  IO.println ("no-role-first " ++ report (checkRaw src {roles with linked := #[], worlds := []} raw false {}) {})
