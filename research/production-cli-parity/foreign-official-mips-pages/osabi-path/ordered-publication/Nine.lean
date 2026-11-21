import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def compareReaders : IO Unit := do
 let some dir ← IO.getEnv "PROBE_INPUT" | throw (IO.userError "missing cases")
 let src ← IO.FS.readBinFile (dir++"/base")
 for (n,index) in [("visible",152),("invalid",4294967295)] do
  let v ← IO.ofExcept (view src)
  let f:=v.format
  let mid ← IO.ofExcept (f.put src f.dynamic 564 .tag 0x7ffffffd)
  let dst ← IO.ofExcept (f.put mid f.dynamic 564 .value index)
  IO.println s!"{n} four={repr (mipsModePublication src dst "/nonexistent".toUTF8 15)}"
  IO.println s!"{n} nine={repr (do let old ← mipsGrowthVersions src none; let new ← mipsGrowthVersions dst none; return old == new)}"
#eval compareReaders
