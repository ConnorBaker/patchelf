import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let start ← IO.monoNanosNow
    match prepareLayout src "libfoo.so".toUTF8 4096 true (some .first) with
    | .error e => IO.println s!"{file} {e} {((← IO.monoNanosNow)-start)/1000}"
    | .ok p => IO.println s!"{file} {p.image.size} {((← IO.monoNanosNow)-start)/1000}"
