import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
private def status (x : Except String α) (summarize : α → String) :=
  match x with | .ok a => "ok " ++ summarize a | .error e => "error " ++ e
def main (args : List String) : IO Unit := do
  for path in args do
    let b ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view b)
    IO.println (status (v.mipsRoles b false) (fun ws => toString (ws.map Prod.fst)))
    IO.println (status (mipsPathObjects b) (fun ws => toString (ws.map fun (p,os) => (p,os.length))))
    IO.println (status (mipsPathVersions b) (fun (_,ws,_) => toString (ws.map (·.1))))
    IO.println (status (retainMipsRoles b b (some id)) (fun _ => "self"))
    match setClassPath b "/nonexistent:$ORIGIN/libs".toUTF8 true none 4096 false with
    | .error why => IO.println ("set error " ++ why)
    | .ok out => IO.FS.writeBinFile "case-output" out; IO.println s!"set ok {out.size}"
