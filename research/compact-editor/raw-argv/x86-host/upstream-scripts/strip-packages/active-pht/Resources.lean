import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private Image.ps Image.ss Image.strtab Image.metadata mapped from Editor.Dynamic

def checkResources (src path : ByteArray) : Except String (List String) := do
  let a ← nameAssignment src (setSearchPath false path) false
  let v := a.v
  let (memory,spans) := a.support
  let pool := a.pool
  let [ph] := (Image.ps v).toList.filter (·.kind == 6) | throw "needs explicit PT_PHDR"
  let some head := (Image.ps v).toList.find? (·.kind == 1) | throw "needs header LOAD"
  let old := ph.va
  let affine := head.va + ph.file.pos
  let (_,k) ← mapped (Image.ps v) ⟨old,ph.extent⟩
  if k != ph.file.pos then throw "program LOAD and PT_PHDR origins disagree"
  let note := fun (z : Except String (Nat × Nat × Header.Writes)) => match z with
    | .ok (pos,va,_) => s!"accept({pos},{va})"
    | .error m => m
  let use := fun (add : List Area) => note (freshPlace src pool (Image.ps v) (Image.ss v) (Image.metadata v)
    {memory with destinations := add ++ memory.destinations} spans (Image.strtab v).alignment none (keepSectionResidue := true))
  return [s!"PHT-va={old} affine={affine} size={ph.extent} file={k} pool={pool.size}",
    match mapped (Image.ps v) ⟨affine,ph.extent⟩ with | .ok (_,atFile) => s!"affine-file={atFile}" | .error m => m,
    use [],use [⟨old+ph.extent-1,1⟩],use [⟨old+ph.extent,1⟩],use [⟨affine,1⟩]]

def main (args : List String) : IO Unit := do
  let [file,arg] := args | throw <| IO.userError "FILE PATHFILE"
  match checkResources (← IO.FS.readBinFile file) (← IO.FS.readBinFile arg) with
  | .ok facts => facts.forM IO.println | .error msg => throw (IO.userError msg)
