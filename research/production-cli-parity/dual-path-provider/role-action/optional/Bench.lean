import Parametric
open Patchelf.Elf ClassView Patchelf.CLI
abbrev Goal := ByteArray → PathNameSource → ByteArray → Bool → Except String PathNameMeaning
@[noinline] def times (f : Goal) (src : ByteArray) (s : PathNameSource) (text : ByteArray) (n : Nat) : IO Unit := do
  let h ← IO.getNumHeartbeats
  let t ← IO.monoNanosNow
  let mut ok := 0
  for _ in [:n] do
    if (f src s text false).isOk then ok := ok+1
  let elapsed ← IO.monoNanosNow
  let h' ← IO.getNumHeartbeats
  IO.println s!"{ok} {text.size} {(h'-h)} {(elapsed-t)}"
def main : IO Unit := do
  let src ← IO.FS.readBinFile "libfixture.so"
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "source"
  for raw in ["newpath".toUTF8,ByteArray.empty,⟨#[0,120]⟩,ByteArray.mk (Array.replicate 4096 65)] do
    for g in [ParametricRole.Old.goal,PathOccurrences.goal] do times g src s raw 2000
