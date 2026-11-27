import Retained

open Editor.Interpreter

/-- Count the fitting source domain on the upstream no-RPATH inputs. On each success
    check all four names on the published bytes and run the identity arm again. -/
def main (args : List String) : IO Unit := do
  let expected :: files := args | throw (IO.userError "expected count and ELF files")
  let path := "/x".toUTF8
  let mut passed := 0
  for file in files do
    let src ← IO.FS.readBinFile file
    unless (set src path).toOption.isSome do throw (IO.userError s!"broader SET refused {file}")
    if let some out := Retained.set? src path [] then
      unless [named out, printName out, runtime out, mappedName out].all (·.toOption == some path)
          && Retained.set? out path [] == some out do
        throw (IO.userError s!"published name or repeat changed on {file}")
      passed := passed + 1
    else
      IO.println s!"refused {System.FilePath.mk file |>.fileName.getD file}"
  unless expected.toNat? == some passed do throw (IO.userError s!"expected {expected}, got {passed}")
  IO.println s!"{passed} of {files.length} admitted the requested name and unchanged repeat"
