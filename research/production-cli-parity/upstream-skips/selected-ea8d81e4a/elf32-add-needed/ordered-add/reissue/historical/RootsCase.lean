import Roots
open Patchelf Elf ClassView OrderedAdd Reissue
#eval show IO Unit from do
  for n in ["ordinary","large","add-needed-anchor","add-needed-anchor-stripped"] do
    let mut priors := []
    for suff in ["",".first",".first.libbar.so",".first.libbar.so.third"] do
      let f := "data/"++n++suff
      unless ← System.FilePath.pathExists f do continue
      let b ← IO.FS.readBinFile f
      let g ← IO.ofExcept (roots b)
      let starts := g.roots.map (·.pos)
      IO.println s!"{n}{suff} starts={starts}, lost={(priors.filter (!starts.contains ·))}"
      priors := starts
