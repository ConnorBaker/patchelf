import Old_mipsGrowthVersions
open Patchelf.Elf Patchelf.Elf.ClassView
def check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)
def main (files : List String) : IO Unit := do
  let a := "A".toUTF8
  let pool := ByteArray.mk #[0,65,0]
  let vals : PathStrings := #[(1,some a),(15,some a),(29,none),(0x6ffffefc,some a)]
  check (setPathRefs (tag := 29) (name := none) (refs := vals) == #[(1,some a),(29,some a),(29,none),(0x6ffffefc,some a)]) "retain"
  check (setPathRefs 29 (some none) vals == #[(1,some a),(29,none),(29,none),(0x6ffffefc,some a)]) "clear"
  check (setPathRefs 29 (some (some .empty)) vals == #[(1,some a),(29,some .empty),(29,some .empty),(0x6ffffefc,some a)]) "present-empty"
  check (setPathRefs 29 (some 1) (#[] : Array (Nat×Nat)) == #[]) "absent"
  let raw := #[(1,1),(15,1),(29,9),(0x6ffffefc,1)]
  check ((pathRoleStrings pool raw).toOption == some vals) "path may lack spelling"
  check (match pathRoleStrings pool #[(0x6ffffefc,9)] with | .error e => e == "invalid retained dynamic string" | _ => false) "unreadable audit"
  check ((refStrings pool #[(0x6ffffefc,9)]).toOption == some #[]) "ignored by four"
  for f in files do
    let b ← IO.FS.readBinFile f
    for q in [none,some (15,a),some (29,.empty)] do
      let v ← IO.ofExcept (mipsGrowthVersions b q)
      let old ← IO.ofExcept (prior_mipsGrowthVersions b q)
      check (old == v) f
      IO.println s!"{f.splitOn "/" |>.getLast!} {q.map Prod.fst} {v.2.1.length} worlds {v.2.2.1.size} linked names"
