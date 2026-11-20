import ProjectedRoom
import OrdinaryInput
import RelocationRequests
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.SourceStage Patchelf.Research.ProductionInsertion

def readRoom (file : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let a ← IO.ofExcept (readOrdinary src)
  let s := "$ORIGIN/lib".toUTF8
  let p := a.placement src s 29
  let bytes := a.payload src s
  let old ← IO.ofExcept (a.v.format.rows src a.dyn.file)
  let demands := RelocationReads.requests old
  IO.println ("demanded source ranges " ++ reprStr demands)
  let keys : List (Nat × Nat) := demands ++ [(2688,0),(0,0),(2^52,24)]
  for key in keys do
    IO.println (repr (key, decide (rangeRoom a.v src p bytes key), decide (projectedRoom a.v src p bytes key),
      a.v.backing src key.1 key.2,a.v.backingWith src.size (loadFields a.v src p) key.1 key.2))

def main : IO Unit := do
  let some file ← IO.getEnv "ROLE_FILE" | throw (IO.userError "missing ROLE_FILE")
  readRoom file
