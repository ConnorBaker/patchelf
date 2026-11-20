import FrozenNames
import CrossVersionSections
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [mode,n] := args | throw (IO.userError "need mode/count")
  let some n := n.toNat? | throw (IO.userError "bad count")
  let f : Format := ⟨true,false⟩
  let b := ByteArray.mk (Array.replicate (64*n+1) (0:UInt8))
  let root : ClassView.Section := ⟨0,0x6ffffffe,⟨0,0⟩,0,n⟩
  let pool : ClassView.Section := ⟨0,3,⟨64*n,1⟩,0,0⟩
  let v : View := ⟨f,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,64*n⟩,(Array.replicate n root).push pool,#[]⟩
  let result := if mode == "old" then do
      let _ ← FrozenRoots.keepSourceSections b [] v v (by simp [Licensed])
      PathVersionNeeds.sections b v
    else do
      let result ← CacheRoles.sectionResult b [] v v (by simp [Licensed])
      result.val
  let roots ← IO.ofExcept result
  unless roots.length == n do throw (IO.userError "short result")
  IO.println roots.length
