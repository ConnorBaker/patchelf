import RoleRead

open ElfTheory Editor

/-- Both the bytes before the requested name and its index are selectable.
    All original string lookups survive because the old table is a prefix. -/
def afterPrefix (base lead path : ByteArray) (clean : 0 ∉ path.data) : StringPool.Choice base path :=
  ⟨(base ++ lead) ++ path.push 0, (base ++ lead).size,
    ⟨lead ++ path.push 0, ByteArray.append_assoc ..⟩, StringPool.allocated _ _ clean⟩

/-- Least table extension fitting the wire and retaining the low byte of the original width. -/
theorem leastExtension (base wire : Nat) :
    let a := ResolutionNote.aligned wire 256
    wire ≤ a ∧ (base+a)%256 = base%256 ∧
      ∀ n, wire ≤ n → (base+n)%256 = base%256 → a ≤ n := by
  dsimp [ResolutionNote.aligned]
  refine ⟨by omega, by omega, ?_⟩
  intros
  omega

def answers (original file path interp : ByteArray) := (Removal.original? original true).any fun old =>
  let i := some interp
  let demand := some (i, i, i)
  PathRole.read file demand == some (PathRole.target old path demand)

/-- Use the directories of an existing equal-width publication. Replace its
    pool and RUNPATH operand with the two components of the same Choice. -/
def realize? (original basis path interp : ByteArray) (separate : Bool) : Option ByteArray := do
  let old ← Removal.original? original true
  let current ← Removal.original? basis true
  let g := current.root
  let lead ← if separate then
      let wire := path.size+1
      pure (ByteArray.mk (Array.replicate (ResolutionNote.aligned wire 256 - wire) (0 : UInt8)))
    else do
      let k := interp.size - path.size
      guard (interp.extract k interp.size == path)
      pure (interp.extract 0 k)
  let base := old.root.strings.bytes original
  if clean : 0 ∉ path.data then
    let c := afterPrefix base lead path clean
    guard (g.strings.len == c.bytes.size && c.index < g.f.limit)
    let row ← current.rows.findIdx? (·.1 == 29)
    let indexWord := g.f.putWord g.named.file.pos ((2*row+1)*g.f.width) c.index
    let b := Header.emit basis [(g.strings.pos, c.bytes), indexWord]
    guard (answers original b path interp)
    return b
  none

def main (args : List String) : IO Unit := do
  match args with
  | [mode, source, basis, dest, path, interp] =>
    let src ← IO.FS.readBinFile source
    let b ← IO.FS.readBinFile basis
    if mode == "check" then
      unless answers src b path.toUTF8 interp.toUTF8 do throw (IO.userError "unexpected ELF readings")
    else
      unless ["shared", "separate"].contains mode do throw (IO.userError "unknown placement")
      let some out := realize? src b path.toUTF8 interp.toUTF8 (mode == "separate")
        | throw (IO.userError "incompatible publication")
      IO.FS.writeBinFile dest out
  | _ => throw (IO.userError "mode, original, basis, destination, RUNPATH and interpreter required")
