import OneInput

open Editor CommandLaw
open private Command Command.mk Word Word.text fileEdit from Main

/-- An identity transformation preserves bytes and publishes exactly on an original symbol hit. -/
theorem renameIdentityFile (src : ByteArray) (file : String) (renames : SymbolRename.NameMap)
    (header : Header.check src = .ok ()) (source : SymbolRename.read src = .ok original)
    (fixed : SymbolRename.renamed original renames = original) :
    fileEdit src (Command.mk false #[Word.text file] (some renames) none none false false .empty false none false none false none false false {} false false false [] [] {} false false false none none []) =
      pure (if original.names.any renames.contains then some src else none) := by
  have stage : SymbolRename.publication src renames none = .ok
      (⟨src,original,source,fixed.symm ▸ source⟩, original.names.any renames.contains) := by
    simp [SymbolRename.publication,Dynamic.witness_ok source,fixed,bind,Except.bind,pure,Except.pure]
  simp [fileEdit,header,stage,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]

#print axioms renameIdentityFile
