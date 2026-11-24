import Editor.Section
open Editor Header
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let (_,ps) ← IO.ofExcept (Section.rows src true)
    let header : Area := ⟨0,(Header.format src).headerSize⟩
    let dir ← IO.ofExcept (Header.tableSpec src true)
    let pht : Area := ⟨dir.pos,dir.stride*dir.count⟩
    let some first := ps.find? (·.kind == 1) | throw (IO.userError "missing LOAD")
    IO.println s!"{file}: file/VA base {first.va}; {pht.len} PHT bytes at {pht.pos}"
    for q in Header.pageSizes do
      let flagsOnly := fun (base : Nat) => (ps.findRev? (fun p => p.kind == 1 && p.extent > 0 &&
        p.va/q ≤ base/q && base/q ≤ (p.va+p.extent-1)/q)).map (fun p => (p.file.pos,p.info))
      IO.println s!"{q} congruent {Header.compatible ps q} header {Header.filePagesWith ps q (fun flags => flags &&& 4 != 0) header.pos (first.va+header.pos) header.len} active {Header.filePagesWith ps q (fun flags => flags &&& 4 != 0) pht.pos (first.va+pht.pos) pht.len} header backing {repr (flagsOnly first.va)}"
