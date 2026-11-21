import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView

def file (va off n : Nat) (readable := true) : LoadPages := ⟨⟨va,n⟩,off,⟨0,0⟩,readable,true⟩
def bss (va n : Nat) (readable := true) : LoadPages := ⟨⟨0,0⟩,0,⟨va,n⟩,readable,false⟩
def insist (b : Bool) (m : String) : IO Unit := unless b do throw (IO.userError m)

def main (args : List String) : IO Unit := do
  let bytes ← IO.FS.readBinFile args[0]!
  let v ← IO.ofExcept (view bytes)
  let src := ByteArray.mk #[65,0,66,0,0]
  let obs := fun layers n => objectPayload v src layers ⟨0,n⟩
  let ref ← IO.ofExcept (obs [file 0 0 5] 5)
  let alt ← IO.ofExcept (obs [bss 0 5,file 0 0 1,file 2 2 1] 5)
  insist (ref==alt) "split same-value backing"
  let swapped ← IO.ofExcept (obs [bss 0 5,file 0 2 1,file 2 0 1] 5)
  insist (ref != swapped) "same byte multiset at wrong addresses"
  insist (!(obs [file 0 0 1,file 2 2 3] 5).isOk) "unmapped interior"
  insist (!(obs [bss 0 5,file 1 0 2 false] 5).isOk) "late unreadable overlap"
  let final ← IO.ofExcept (obs [file 1 0 2 false,bss 0 5] 5)
  let padded ← IO.ofExcept (obs [file 0 5 5] 5)
  insist (final==padded) "EOF partial-page zero vs BSS"
  insist (!(obs [file 0 4095 2] 2).isOk) "rounded EOF crossing"
  let text := "memcpy".toUTF8
  let changed ← IO.ofExcept (PathVersionPlacement.clearVersions bytes [text])
  insist (changed != bytes) "version action did not change input"
  IO.println "six ordered/EOF/hole controls passed; changed public clearVersions succeeded"
