import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd
def check (src out : ByteArray) (q : Span) (lib : ByteArray) : Except String Unit := do
  let a : FlagArgs := {values := [("--remove-needed",.inr lib)]}
  checkDependencyRequest src out q a (.request [] [lib] [])
def display {α} : Except String α → String
  | .ok _ => "ok"
  | .error e => e
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "input output")
  let src ← IO.FS.readBinFile input
  let lib := "libbar.so".toUTF8
  let p ← IO.ofExcept (DirectRemoval.plan src [lib])
  let fix := p.out.set! 8020 src[8020]!
  IO.println s!"source cell {src[8020]!} logical survivor {p.out[8020]!} tried cell {fix[8020]!}"
  IO.println s!"source plan target {display (check src p.out p.cursor lib)}; alternate target {display (check src fix p.cursor lib)}"
  IO.println s!"ordinary producer {display (directDependencyRemoval src [lib])}"
  IO.FS.writeBinFile output fix
