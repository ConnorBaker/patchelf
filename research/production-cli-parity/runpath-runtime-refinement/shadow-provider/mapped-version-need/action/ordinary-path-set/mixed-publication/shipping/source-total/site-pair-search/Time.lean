import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (elect src) | throw (IO.userError "role")
    let t ← IO.monoNanosNow
    let mut ok := 0
    for _ in [:8] do
      let raw ← pure "$ORIGIN/a".toUTF8
      let value := mixedPathPlan src raw [("libchoice.so".toUTF8,"VER_2".toUTF8)] s
      ok := ok + (if value.isOk then 1 else 0)
    IO.println s!"{file} {ok} {(← IO.monoNanosNow)-t}"
