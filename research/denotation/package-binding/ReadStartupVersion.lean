import StartupVersion
import Std.Tactic.BVDecide
open PackageBinding Editor Header

-- At every bias below 2^48, including the measured processes, the high halfword
-- returns any 16-bit key installed at this position in the explicit addend.
theorem high_field (bias : BitVec 64) (k : BitVec 16) (admitted : bias < 0x1000000000000#64) :
    (bias + (k.zeroExtend 64 <<< 48)).extractLsb' 48 16 = k := by bv_decide

-- On these requester-only inputs glibc calloc-initializes through the highest
-- key. A missing row below that key has zero hash and selects an unversioned lookup.
private def emptySlot (b : ByteArray) (key : Nat) := ElfInput.withStrings b fun _ ps values one strings => do
  let rows ← ElfInput.demands b strings ps (← one 0x6ffffffe) (← one 0x6fffffff)
  return (values 0x6ffffffc).isEmpty && rows.any (fun r => key < r.1) && rows.all (fun r => r.1 != key)

def main (args : List String) : IO Unit := do
  let [cases] := args | throw (IO.userError "pass the path to the guest observations")
  for line in ← IO.FS.lines cases do
    let [file,base,pointer,oldWord,newWord,anchor,api] := line.splitOn " " | throw (IO.userError "invalid observed row")
    let some bias := base.toNat? | throw (IO.userError "invalid bias")
    let some vers := pointer.toNat? | throw (IO.userError "invalid comparison coordinate")
    let b ← IO.FS.readBinFile file
    let p ← IO.ofExcept (StartupVersion.phase b (BitVec.ofNat 64 bias))
    let f := format b
    let staticPkg ← IO.ofExcept (ElfInput.readSlots b [0x20000,0x20008])
    let answers ← IO.ofExcept ([0x1fe8c,vers].mapM fun va => p.word f va 1)
    let names := fun (x : Package) => x.imports.map (fun i => String.fromUTF8! i.version)
    unless answers.map toString == [oldWord,newWord] do throw (IO.userError s!"different phase words for {file}")
    match p.imports [0x20000,0x20008] with
    | .ok pkg =>
      unless names pkg == [anchor,api] do throw (IO.userError s!"different version demand for {file}")
      IO.println s!"{file}: {answers} {names staticPkg} -> {names pkg}"
    | .error err =>
      let saved ← IO.ofExcept (emptySlot b (answers[1]! % 32768))
      unless err == "unresolved version slot" && saved && anchor == "VERS_2" && api == "VERS_1" do
        throw (IO.userError s!"unsupported package case for {file}: {err}")
      IO.println s!"{file}: {answers}, empty saved slot, observed {anchor} from unversioned lookup"
