import ResidualFile

open Editor.Header Editor.ResolutionNote

/-- Retaining the decoded file offset rules out every shared nonwrapping displacement
    when the required mapped head and the old-address subscriber demand different bytes. -/
theorem no_common_shift (old new : Entry) (shift : Nat) (byte : Nat → Option UInt8)
    (file : new.file.pos = old.file.pos + shift) (offset : new.file.pos = old.file.pos)
    (mapped : new.va = old.va + shift) (target : byte new.va = some required)
    (held : byte old.va = some original) (different : required ≠ original) : False := by
  have zero := Nat.add_eq_left.mp (file.symm.trans offset)
  simp [zero] at mapped
  rw [mapped, held] at target
  exact different (Option.some.inj target.symm)

/-- On one original, compare three representatives at the actual reader. -/
def main (args : List String) : IO Unit := do
  let original :: advanced :: fixed :: mixed :: headerByte :: packetByte :: controls := args |
    throw (IO.userError "expected source, candidates and two original subscriber offsets")
  let src ← IO.FS.readBinFile original
  let some h := headerByte.toNat? | throw (IO.userError "header byte")
  let some b := packetByte.toNat? | throw (IO.userError "packet byte")
  let some want := OccurrenceErase.remaining src | throw (IO.userError "missing source meaning")
  let some old := ResidualFile.erase? src [⟨b,1⟩] | throw (IO.userError "original packet subscriber refused")
  unless (ResidualFile.erase? src [⟨h,8⟩]).isNone && ResidualFile.erase? src == some old do
    throw (IO.userError "expected the original header subscriber alone to veto the binder")
  let moved ← IO.FS.readBinFile advanced
  let compact ← IO.FS.readBinFile fixed
  let separate ← IO.FS.readBinFile mixed
  unless (ResidualFile.erase? src [⟨h-8,8⟩,⟨b,1⟩]).isNone &&
      separate.extract (h-8) h == src.extract (h-8) h && separate[b]? == src[b]? do
    throw (IO.userError "same-displacement binder unexpectedly satisfied the separate subscribers")
  let admitted ← controls.mapM (fun (path : String) => IO.FS.readBinFile (System.FilePath.mk path))
  unless (old :: moved :: compact :: separate :: admitted).all (fun out => state out == want && out.size == src.size) &&
      moved[h]? != src[h]? && compact[h]? == src[h]? &&
      moved[b]? == src[b]? && compact[b]? != src[b]? do
    throw (IO.userError "original residual or original subscribers disagree")
