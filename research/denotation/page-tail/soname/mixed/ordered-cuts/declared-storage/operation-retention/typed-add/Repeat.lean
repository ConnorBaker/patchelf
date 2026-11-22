import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
 let b ← IO.FS.readBinFile args[0]!
 let pre ← IO.FS.readBinFile args[1]!
 let other ← IO.FS.readBinFile args[1]!
 let views := #[pre,other]
 let d ← IO.ofExcept (InitialLoadTail.fromImage b)
 let placed ← IO.ofExcept (InitialLoadTail.place d pre)
 let begin ← IO.monoNanosNow
 for _ in [:32] do
   let i ← IO.rand 0 1
   let out := views[i]!
   if args[2]! == "prior" || placed != out then
     IO.ofExcept (InitialLoadTail.retain d (← IO.ofExcept (view out)) out)
 let stop ← IO.monoNanosNow
 IO.println (stop-begin)
