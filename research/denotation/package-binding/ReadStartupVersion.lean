import StartupVersion
import GnuLookup
import Std.Tactic.BVDecide
open PackageBinding Editor Header

-- At every bias below 2^48, including the measured processes, the high halfword
-- returns any 16-bit key installed at this position in the explicit addend.
theorem high_field (bias : BitVec 64) (k : BitVec 16) (admitted : bias < 0x1000000000000#64) :
    (bias + (k.zeroExtend 64 <<< 48)).extractLsb' 48 16 = k := by bv_decide

def main (args : List String) : IO Unit := do
  let [cases] := args | throw (IO.userError "pass the path to the guest observations")
  let symbols := ["anchor".toUTF8,"api".toUTF8]
  let root := (System.FilePath.mk cases).parent.getD "."
  let provider ← IO.FS.readBinFile (root / "old/libhiapi.so")
  unless provider == (← IO.FS.readBinFile (root / "new/libhiapi.so")) do throw (IO.userError "providers differ")
  let rows ← IO.ofExcept (GnuProvider.read provider symbols)
  for line in ← IO.FS.lines cases do
    let [file,base,pointer,oldWord,newWord,anchor,api] := line.splitOn " " | throw (IO.userError "invalid observed row")
    let some bias := base.toNat? | throw (IO.userError "invalid bias")
    let some vers := pointer.toNat? | throw (IO.userError "invalid comparison coordinate")
    let b ← IO.FS.readBinFile file
    let p ← IO.ofExcept (StartupVersion.phase b (BitVec.ofNat 64 bias))
    let f := format b
    let answers ← IO.ofExcept ([0x1fe8c,vers].mapM fun va => p.word f va 1)
    unless answers.map toString == [oldWord,newWord] do throw (IO.userError s!"different phase words for {file}")
    let refs ← IO.ofExcept (ElfInput.savedSlotsWith b [0x20000,0x20008] (fun f _ => p.word f))
    let mut chosen := #[]
    for (name,slot) in refs do
      let some row := slot.bind GnuProvider.ofSlot |>.bind (GnuProvider.winner (GnuProvider.named rows name)) |
        throw (IO.userError s!"no safe definition for {name} in {file}")
      chosen := chosen.push (row.label.map String.fromUTF8!)
    unless chosen.toList == [some anchor,some api] do throw (IO.userError s!"different binding for {file}")
    IO.println s!"{file}: {answers} -> {chosen}"
