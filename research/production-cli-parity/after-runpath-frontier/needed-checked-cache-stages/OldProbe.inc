namespace Patchelf.Research.NeededPublic
open Elf
#eval show IO Unit from do
  let some file ← IO.getEnv "NEEDED_INPUT" | throw (IO.userError "missing input")
  let some out ← IO.getEnv "MID_OUTPUT" | throw (IO.userError "missing intermediate output")
  let src ← IO.FS.readBinFile ⟨file⟩
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let ⟨i,_,room⟩ ← IO.ofExcept (availableNote src pe.elf)
  assert! i > 0
  have _proof := room.drops
  let ⟨mid,_⟩ ← IO.ofExcept (ResolutionCache.removeWithProgramMap src pe.elf)
  IO.FS.writeBinFile ⟨out⟩ mid
  IO.println (repr i)
end Patchelf.Research.NeededPublic
