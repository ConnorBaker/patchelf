/- Appended to Editor/Dynamic.lean solely to run its existing private allocator. -/
open Editor Header Dynamic

private theorem activeRowFileOffset (area : Area) (live : List WordRow) (i : Nat) (hi : i < live.length) :
    ((locatedRows ⟨true,false⟩ area live)[i]'(by simpa [locatedRows] using hi)).operand - 8 = area.pos+i*16 := by
  simp [locatedRows,Format.width,Format.pick,Nat.add_mul]
  omega

private def comparePlacements (src path : ByteArray) : Except String (Bool × Nat × Nat) := do
  let v ← image src
  let scope ← Section.inSections src v.ss
  let ver ← namedIn scope ".gnu.version_d"
  let arr ← namedIn scope ".fini_array"
  let (_,seen) ← v.placementReads src
  let spans := seen ++ (v.ss.toList.filter (·.kind != 8)).map (·.file)
  let bytes := ver.file.bytes src ++ v.pool ++ path.push 0
  let gap := (bytes.size+15)/8*8
  let payload := bytes ++ ⟨Array.replicate (gap-bytes.size) 0⟩
  let location := beforeLoad v src payload spans (sourcePages v.ps none)
  return (location.isSome,gap,arr.va-8)

def main (args : List String) : IO Unit := do
  let [file,path] := args | throw (IO.userError "expected input and requested RUNPATH")
  IO.println (repr (← IO.ofExcept (comparePlacements (← IO.FS.readBinFile file) path.toUTF8)))
