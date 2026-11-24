import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private Image image Image.ps Image.strtab Image.load Image.placementReads Image.references
  sourcePages Image.editReads detached from Editor.Dynamic
def main (args : List String) : IO Unit := do
  let [original,stage,actual,target] := args | throw (IO.userError "expected original stage final desired")
  let src ← IO.FS.readBinFile original
  let mid ← IO.FS.readBinFile stage
  let out ← IO.FS.readBinFile actual
  let v ← IO.ofExcept (image src)
  let f ← IO.ofExcept (image mid)
  let world := fun (v : Image) => sourcePages (Image.ps v) (some (Image.strtab v,(Image.load v).info))
  let refs ← IO.ofExcept (Image.references v src)
  let req := setSearchPath false target.toUTF8
  let (_,spans) ← IO.ofExcept (Image.editReads v src refs req)
  let (off,after) := ((Image.strtab v).file.pos, Image.placementReads f mid)
  let next := (detached v f src mid refs req spans).map (fun ws => emit mid (ws.map (fun (i,b) => (off+i,b))))
  if (next.getD mid) != out then throw (IO.userError "observed output differs from reached winner")
  let why := match after with | .ok _ => "read" | .error msg => msg
  IO.println s!"worlds {world v} -> {world f}; {why}; candidate={next.isSome}; fallback={next == none || next == some mid}; old={off} new={(Image.strtab f).file.pos}"
