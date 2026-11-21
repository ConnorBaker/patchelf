import GroupedConstruction
import Instance
open Patchelf Elf ClassView PoolAppend PrefixFamily
private def showResult (x : Except String α) := match x with
  | .ok _ => "ok"
  | .error m => "error "++m
def nextCases : IO Unit := do
  let some file ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing original")
  let src ← IO.FS.readBinFile file
  for (lbl,b) in [("original",src), ("extra-mem",src.set! 168 37),
    ("jmprel",src.set! (0x544+17*8+7) 0xff),("versym",src.set! (0x544+23*8+7) 0xff)] do
    let cert := showResult (certificate b)
    for (n,tag) in [(12,29),(2685,15),(2686,29)] do
      let text := String.ofList (List.replicate n 'x')
      let raw := text.toUTF8
      let prep := do (← original b raw).prepare tag 4096 |>.map (fun _ => ())
      let direct := Direct.prepare b raw tag 4096
      let cmd := I386Construction.mainCommand b text false (tag==15)
      IO.println s!"{lbl} n={n} tag={tag} cert={cert} prepared={showResult prep} direct={showResult direct} main={showResult cmd}"
#eval nextCases
