import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView I386Image OrderedAdd
def bytes (xs : StringRefs) := xs.toList.map fun x => String.fromUTF8? x.2
def rowsNames (xs : List (Nat × ByteArray)) := xs.map fun x => String.fromUTF8? x.2
def main (args : List String) : IO Unit := do
  for fname in args do
    let src ← IO.FS.readBinFile fname
    let v ← IO.ofExcept (view src)
    let some ls := v.i386Pages src | throw (IO.userError "pages")
    let some q := dependencyCursor src | throw (IO.userError "cursor")
    let rs ← IO.ofExcept (v.activeRuntimeRows src q.pos q.len (some ls))
    let strict := fun rows => do
      let (_,p) ← v.mappedPool src ls rows
      return bytes (← refStrings p rows (· == 1))
    let real := fun rows => (mappedNames src ls rows).map rowsNames
    IO.println s!"{fname}: strict {repr (strict rs)}; cursor {repr (real rs)}"
    let dup := #[(5,0)] ++ rs
    IO.println s!"duplicate STRTAB: strict {repr (strict dup)}; cursor {repr (real dup)}"
    IO.println s!"no NEEDED, no pointer: strict {repr (strict #[])}; cursor {repr (real #[])}"
