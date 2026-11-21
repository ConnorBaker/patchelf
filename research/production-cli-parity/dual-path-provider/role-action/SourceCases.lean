import Goal64
open Patchelf.Elf ClassView Patchelf.CLI Role64
def readCase (file : String) (expected : Bool) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "missing source"
  let read := fun (rs : PathStrings) => rs.map fun (k,n) => (k,n.getD .empty)
  unless MappedPathSet.mapStrings (fun refs => (read refs).map named) s.meaning == s.meaning do
    throw <| IO.userError "incomplete original"
  unless PathOccurrences.multiple s == !expected do throw <| IO.userError "occurrence classification"
  for force in [false,true] do
    for raw in ["newpath".toUTF8,ByteArray.empty,⟨#[0,120]⟩,⟨#[97,0,98]⟩] do
      let goal ← IO.ofExcept (PathOccurrences.goal src s raw force)
      let proposed := MappedPathSet.mapStrings (fun refs =>
        ordered ((observePathRole (read refs)).request (some (if force then 15 else 29,raw)) [])) s.meaning
      unless (goal == proposed) == expected do throw <| IO.userError "request mismatch"
  IO.println s!"{file} linked={s.linked.size} page worlds={s.worlds.length} eight trials singleton={expected}"
def main : IO Unit := do
  readCase "libfixture.so" true
  readCase "15-29.so" false
  readCase "29-15.so" false
