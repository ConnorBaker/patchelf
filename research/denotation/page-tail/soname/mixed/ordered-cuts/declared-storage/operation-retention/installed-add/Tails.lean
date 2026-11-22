import Patchelf.Elf.InitialLoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
def report (data : ByteArray) : Except String (List String) := do
  let v ← view data
  let mut lines := []
  for mode in [ProgramTableUse.linuxMain,.glibcOpened] do
    let (ls,_) ← InitialLoadTail.activation v data mode
    for i in [:v.segments.size] do
      let row := v.format.field data v.format.program (v.phBase i)
      let file := row .fileSize
      let mem := row .memorySize
      if row .kind == 1 && file < mem then
        let (_,bytes) ← objectPayload v data ls ⟨row .address+file,mem-file⟩
        lines := s!"{match mode with | .linuxMain => "linux" | _ => "glibc"} {i} {mem-file} {bytes.size}" :: lines
  return lines.reverse
def main (args : List String) : IO Unit := do
  for f in args do
    match report (← IO.FS.readBinFile f) with
    | .ok rows => IO.println s!"{f}\t{rows}"
    | .error msg => IO.println s!"{f}\tERROR {msg}"
