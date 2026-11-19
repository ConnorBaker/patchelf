import OwnersWitness
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.SourceStage

def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw (IO.userError "admit|transport INPUT")
  let src ← IO.FS.readBinFile path
  let v ← IO.ofExcept (view src)
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let ds ← IO.ofExcept (uniqueIndex v.sections (· == pool) "dynamic string pool")
  let move : Move := ⟨ds,pool,pool.file,pool.addr+4096,pool.file.bytes src⟩
  let staged := src.push 0x51
  match mode with
  | "admit" =>
    let noWrite ← IO.ofExcept (certifiedNoWrite v src staged move)
    let actual ← IO.ofExcept (transportOwners v src staged #[move])
    if actual != noWrite.val then throw (IO.userError "scanner disagrees with proof")
    IO.println s!"ds={ds} staged size={staged.size} unchanged"
  | "transport" =>
    let actual ← IO.ofExcept (transportOwners v src staged #[move])
    let diffs := (List.range staged.size).filter fun i => actual[i]? != staged[i]?
    IO.println s!"ds={ds} changed bytes={diffs}"
  | _ => throw (IO.userError "unknown mode")
