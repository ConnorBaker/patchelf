import CacheImportRole
open Patchelf.Elf ClassView PathVersionNeeds VersionSupport
def main (args : List String) : IO Unit := do
  for file in args do
    let bytes ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "missing original")
    for (page,roles) in s.worlds do
      for r in roles do
        let ordinals := r.uses.foldl (fun (m : Std.HashSet Nat) u => m.insert u.2.2) {}
        IO.println s!"{file} page={page} pht={r.phtOrigin} uses={r.uses.size} ordinals={ordinals.size} localRoots={(defRoots r).size} named={CacheRoles.OriginNames r}"
