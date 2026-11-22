import PayloadPage
import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "fixture")
  let v ← IO.ofExcept (view (← IO.FS.readBinFile file))
  let src := ByteArray.mk #[73]
  let layer : LoadPages := ⟨⟨8192,1⟩,4096,⟨0,0⟩,true,true⟩
  let read := fun p => (objectPayload v src [layer] ⟨8192,1⟩ p).map fun (n,b) => (n,b.isEmpty)
  match read 4096, read 8192 with
  | .error "i386 mapping extends past its backing file", .ok (1,true) =>
    IO.println "4096 refuses; 8192 admits one zero-valued padded byte"
  | _,_ => throw (IO.userError "backing domain unexpectedly equal")
