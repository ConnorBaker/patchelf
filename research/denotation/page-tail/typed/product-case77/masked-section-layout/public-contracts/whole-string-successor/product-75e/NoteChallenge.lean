import NoteWindow
open Patchelf Elf ClassView MappedPathSet StoredNeeded I386Image PoolSource
namespace Moved
def checkWindow (src : ByteArray) (ws : Words) : IO Unit := do
  let v ← IO.ofExcept (view src)
  let original ← IO.ofExcept (roleNotes src)
  let file := Staged.file src ws ⟨0,0⟩ {}
  let projected ← IO.ofExcept (NoteWindow.roles file v)
  let actual ← IO.ofExcept (roleNotes (emit src ws))
  IO.println s!"original-equality={original == projected} projected=actual:{projected == actual}, first group={repr (projected.head?.map fun w => w.2.head?.bind (·.head?) |>.bind (·.head?) |>.map (·.1))}"
end Moved
def main (argv : List String) : IO Unit := do
  let [file] := argv | throw (IO.userError "original")
  let src ← IO.FS.readBinFile file
  Moved.checkWindow src []
  Moved.checkWindow src [(⟨896844,1⟩,⟨#[85]⟩)]
