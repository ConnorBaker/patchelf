import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args[0]!
  let v ← IO.ofExcept (view b)
  let n := 131072
  let file := [LoadPages.mk ⟨0,n⟩ 0 ⟨0,0⟩ true true]
  let zero := [LoadPages.mk ⟨0,0⟩ 0 ⟨0,n⟩ true false]
  let bytes := ByteArray.mk (Array.replicate n 0)
  let obj := fun input layers => objectValues v input layers [⟨0,1,none,⟨0,n⟩⟩]
  let source ← IO.mkRef (bytes,file,zero)
  let start ← IO.monoNanosNow
  let mut checked := 0
  for _ in [:4] do
    let (bs,ls,rs) ← source.get
    let x ← IO.ofExcept (obj bs ls)
    let y ← IO.ofExcept (obj b rs)
    unless x == y do throw (IO.userError "file-zero and BSS values disagree")
    checked := checked+x.length
  IO.println s!"file-zero/BSS 128KiB: {checked} equal pairs, {((← IO.monoNanosNow)-start)/4} ns/pair"
