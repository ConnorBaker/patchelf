import Editor.FirstRunpath

open Editor Header Dynamic

def main (files : List String) : IO Unit := do
  for file in files do
    let b ← IO.FS.readBinFile file
    let (_,ps) ← IO.ofExcept (Section.rows b true)
    let scope ← IO.ofExcept (Section.scope b)
    unless pageSizes.filter (compatible ps) == pageSizes do throw (IO.userError "lost a page world")
    for n in [".plt",".gnu.version_d",".dynstr",".dynamic",".fini_array"] do
      let s ← IO.ofExcept (scope.lookup n.toUTF8)
      unless pageSizes.all (fun q => filePagesWith ps q (fun flags => flags &&& 4 != 0) s.file.pos s.va s.file.len) do
        throw (IO.userError s!"disagreement at {file} {n}")
