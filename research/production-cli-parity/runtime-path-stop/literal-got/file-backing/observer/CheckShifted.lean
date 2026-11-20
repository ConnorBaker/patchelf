import PlacedRows
open Patchelf.Research.BackingChoice
def main (args : List String) : IO Unit := do
  let [root,outputs] := args | throw (IO.userError "source and output directories required")
  for pag in [4096,16384,65536] do
    for name in ["match-symbols","match-stripped","adjacent-symbols","adjacent-stripped"] do
      let src ← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".guarded.so"))
      let p ← IO.ofExcept (placement src pag)
      let dest ← IO.FS.readBinFile (System.FilePath.mk outputs / toString pag / (name ++ ".so"))
      if rows : p.rowFits then
        if fit : p.fits src then
          have _ := p.actual_rows rows fit
          let actual ← IO.ofExcept (p.format.rows dest p.dynamic)
          let written ← IO.ofExcept (remove src pag)
          if actual != p.kept.toArray || written != dest then throw (IO.userError "emitted bytes or decoded rows differ")
          IO.println s!"{pag}\t{name}\t{p.dynamic.pos}\t{actual}"
        else throw (IO.userError "source write license refused")
      else throw (IO.userError "source numeric table guard refused")
