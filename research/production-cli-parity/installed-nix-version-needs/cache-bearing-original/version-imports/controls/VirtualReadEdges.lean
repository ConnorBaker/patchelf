import CacheVirtualRead
open Patchelf.Elf ClassView StoredNeeded
def region (address file len : Nat) : LoadPages := ⟨⟨address,len⟩, file, ⟨0,0⟩, true, true⟩
def main (args : List String) : IO Unit := do
  let v ← IO.ofExcept (view (← IO.FS.readBinFile args.head!))
  let wire : ByteArray := ⟨#[65,66,65,66,0,65,42]⟩
  let old := [region 100 0 2]
  let duplicate := [region 100 2 2]
  let changed := [region 100 5 2]
  let split := [region 100 0 1,region 101 3 1]
  let one (label : String) (from_ to_ : List LoadPages) (ws : Words) (width : Nat) := do
    let answer := CacheRoles.sharedRead wire ws v v from_ to_ 100 width
    let physical := fun layers => pageOrigin layers ⟨100,width⟩
    let actual := v.runtimeBytes (some to_) (emit wire ws) 100 width
    IO.println s!"{label} old={repr (physical from_)} new={repr (physical to_)} qualified={answer.isOk} actual={repr (actual.map ByteArray.data)}"
  one "distinct-equal" old duplicate [] 2
  one "distinct-changed" old changed [] 2
  one "source-agreement-after-write" old changed [(⟨6,1⟩,⟨#[66]⟩)] 2
  one "required-byte-lost" old duplicate [(⟨3,1⟩,⟨#[67]⟩)] 2
  one "mapped-split" old split [] 2
  one "empty-selection" old split [] 0
  let zeros : List LoadPages := [⟨⟨0,0⟩,0,⟨100,1⟩,true,false⟩]
  one "zero-fill-agrees" [region 100 4 1] zeros [] 1
  one "zero-fill-disagrees" old zeros [] 1
  one "split-restored-by-write" old [region 100 5 1,region 101 6 1] [(⟨6,1⟩,⟨#[66]⟩)] 2
