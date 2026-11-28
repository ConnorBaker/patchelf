import ElfTheory.LoadMapping
import Editor.Dynamic
open Editor Header

/-- Report the two original bytes at the exported api ordinal in each compatible world. -/
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let f := format src
    let ((_,ps),_) ← IO.ofExcept (readDirectory src)
    let some d := ps.find? (·.kind == 2) | throw (IO.userError "missing PT_DYNAMIC")
    let rows ← IO.ofExcept (Dynamic.wordsIn f (d.file.bytes src))
    let [(_,va)] := rows.filter (·.1 == 0x6ffffff0) | throw (IO.userError "ambiguous DT_VERSYM")
    for q in pageSizes.filter (compatible ps) do
      let some [area] := ElfTheory.LoadMapping.originalFiles? src ps [q] [⟨va+2,2⟩]
        | throw (IO.userError "not a file-backed version word")
      IO.println s!"{q} {area.pos} {← IO.ofExcept (f.read src area.pos 2)}"
