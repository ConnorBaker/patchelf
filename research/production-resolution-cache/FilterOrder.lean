import ElfTheory.CachedReplacement

open Editor Editor.Header ElfTheory Removal CachedReplacement

/-- Offer a row edit on the original, then pay for erasure on the row-edited file. -/
private def rowsFirst (src : ByteArray) (rule : Filter) : Option ByteArray := do
  let o ← original? src
  let image ← DynamicRows.select? o.root.f (o.root.named.file.bytes src) (rule.vote o.tables) o.rows
  let held ← o.support? image.after image.bytes false
  guard (licensed o image.bytes held)
  let rows := emit src [(o.root.named.file.pos, image.bytes)]
  CacheEdit.invalidateWith? rows (fun _ => some ⟨[], rfl⟩) CacheEdit.residualErase?

def main (args : List String) : IO Unit := do
  let file :: dest :: names := args | throw (IO.userError "expected input, output and optional NEEDED names")
  let rule := if names.isEmpty then Filter.paths else Filter.needed (names.map String.toUTF8)
  let src ← IO.FS.readBinFile file
  let some out := rowsFirst src rule | throw (IO.userError "row-first construction refused")
  IO.FS.writeBinFile dest out
  let selected := remove? src rule
  IO.println s!"selected={selected.isSome} sameFile={selected == some out} originalNotes={OccurrenceErase.remaining src == some (ResolutionNote.state out)}"
