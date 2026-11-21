import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source file")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let names ← IO.ofExcept (v.dynamicStrings src (· == 1))
  let codes := rows.toList.filterMap fun (t,n) => if t == 1 then some n else none
  let old := codes.zip (names.toList.map Prod.snd)
  let needle := "libbar.so".toUTF8
  for (label,target,expect) in [
      ("present", "libfoo.so".toUTF8, [116,116]),
      ("proper suffix", "bar.so".toUTF8, [129]),
      ("empty", ByteArray.empty, old.map fun (i,n) => i+n.size),
      ("interior zero", "libfoo.so".toUTF8 ++ ⟨#[0,0xff]⟩, []),
      ("initial zero", ByteArray.mk #[0,0xff], []),
      ("non-UTF8", ByteArray.mk #[0xff], [])] do
    let edit := DependencyEdit.request [] [] [(needle,target)]
    let rs ← IO.ofExcept (neededSlots src v.format dyn.file.pos rows old edit)
    let ds := rs.filterMap Sum.getRight?
    let some (_,found) := ds[2]? | throw (IO.userError "expected changed linked entry")
    unless found == expect do throw (IO.userError s!"{label} offers {found}, expected {expect}")
    IO.println s!"{label}: {found}"
