import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile path
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let ns ← IO.ofExcept (v.dynamicStrings src (· == 1))
  let ids := rows.toList.filterMap fun (t,n) => if t == 1 then some n else none
  let edit := DependencyEdit.request [] [] [("libbar.so".toUTF8,"libfoo.so".toUTF8)]
  let (i,n) :: more := ids.zip (ns.toList.map Prod.snd) | throw (IO.userError "missing names")
  let .error msg := neededSlots src v.format dyn.file.pos rows ((i+1,n)::more) edit
    | throw (IO.userError "expected original row/index failure")
  unless msg == "different dependency row count" do throw (IO.userError msg)
  IO.println msg
