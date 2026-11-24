import Local
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic Acquisition
open private Image image Image.objectValues Image.dynamicObjects from Editor.Dynamic
def test (src : ByteArray) (i : Nat) : Except String String := do
  let v ← image src
  let q := (Image.objectValues v).run
  let change := [(i,ByteArray.mk #[88])]
  let restore := change ++ [(i,ByteArray.mk #[67])]
  let old ← Image.dynamicObjects v src
  let changed ← Image.dynamicObjects v (emit src change)
  let kept ← Image.dynamicObjects v (emit src restore)
  return s!"{Fit.Projected.permits src change q},{Fit.Projected.permits src restore q},{preserves src [⟨i,1⟩] restore},{old.length},{changed.length},{kept.length},{kept == old}"
def main (args : List String) : IO Unit := do
  let [file,pos] := args | throw <| IO.userError "file position"
  IO.println (← IO.ofExcept (test (← IO.FS.readBinFile file) pos.toNat!))
