import ExactObjects
open Patchelf Elf ClassView MappedPathSet PoolSource Moved
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let raw := "$ORIGIN/../lib".toUTF8
  let start ← IO.monoMsNow
  let r ← IO.ofExcept (qualify src raw)
  IO.eprintln s!"reached cleanup ms {(← IO.monoMsNow)-start}"
  let ⟨t,ht⟩ ← IO.ofExcept r.reopen
  IO.eprintln s!"reopened fresh target ms {(← IO.monoMsNow)-start}"
  let outcome := (Objects.retainedAt r t ht).map (fun _ => ())
  let actual := retainChanged src r.clean
  IO.println s!"source qualification {repr outcome}; actual retainChanged {repr actual}"
  IO.eprintln s!"total ms {(← IO.monoMsNow)-start}"
