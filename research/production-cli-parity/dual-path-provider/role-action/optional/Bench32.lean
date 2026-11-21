import Patchelf.Elf.PathRoleRequest
import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf ClassView
@[noinline] def count (old new : List StringRefs) (names : List (ByteArray × ByteArray)) : IO Unit := do
  let h ← IO.getNumHeartbeats
  let mut n := 0
  for _ in [:10000] do
    if (checkPathRoleRequest old new (some (29,"new".toUTF8)) names).isOk then n := n+1
  let cost ← IO.getNumHeartbeats
  IO.println s!"{n} {(cost-h)}"
def main : IO Unit := do
  let b ← IO.FS.readBinFile "original32.elf"
  let r ← IO.ofExcept (do (← view b).stringRoles b pathStringTag)
  let fresh := r.map (·.push (29,"new".toUTF8))
  count r fresh []
  count r fresh [("libc.so.6".toUTF8,"libc.so.6".toUTF8)]
  count r fresh.dropLast []
