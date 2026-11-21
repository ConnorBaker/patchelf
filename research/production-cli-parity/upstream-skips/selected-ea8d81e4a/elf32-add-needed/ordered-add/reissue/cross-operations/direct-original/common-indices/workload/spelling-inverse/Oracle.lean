import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source file")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let table : StringTable := ⟨pool.file.bytes src⟩
  let text := "printf".toUTF8
  let some code := table.findOffsetOf text | throw (IO.userError "expected unrelated stored symbol spelling")
  unless table.lookup code == some text do throw (IO.userError "unreadable stored spelling")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let names ← IO.ofExcept (v.dynamicStrings src (· == 1))
  let ids := rows.toList.filterMap fun (t,n) => if t == 1 then some n else none
  let edit := DependencyEdit.request [] [] [("libbar.so".toUTF8,text)]
  let offers ← IO.ofExcept (neededSlots src v.format dyn.file.pos rows (ids.zip (names.toList.map Prod.snd)) edit)
  let ds := offers.filterMap Sum.getRight?
  unless ds.any (·.2.isEmpty) do throw (IO.userError "expected original offer refusal")
  let .error msg := NeededIndex.solve src v.format ds [] | throw (IO.userError "unexpected solver success")
  IO.println s!"linked lookup({code}) = printf; old NEEDED suffix/equality offers refuse with {msg}"
