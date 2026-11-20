import ProjectFile
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.NeededRoleRows

namespace VersionWord.Joint
structure Spelled (src old text : ByteArray) where
  owner : Owner src
  words : Words
  reads : List Span
  original : spellingMaterials src old text owner.source = .ok (words,reads)
  generated : spellBytes src words reads = .ok (emit src words)
  demand : ∀ w ∈ words, w.1.bytes (emit src words) = w.2
  retained : retainRuntimeRelocations src (emit src words) = .ok ()
  checked : MappedRequirements.checkElected (some owner.source) (emit src words) [(old,text)] = .ok ()

def qualifySpelling (src old text : ByteArray) : Except String (Spelled src old text) := do
  let o ← owner src
  let ⟨(ws,reads),source⟩ ← record (spellingMaterials src old text o.source)
  let ⟨ok⟩ ← needProof (Licensed src ws reads) "inconsistent dependency spelling"
  let roles ← projectFile src ws [(old,text)] o
  let ⟨values⟩ ← needProof ((o.source.meaning [(old,text)] == roles.target.meaning []) = true)
    "original role values cannot express the dependency change"
  let law := spellBytes_useful ok
  return ⟨o,ws,reads,source,law.1,law.2.2,roles.retained,by
    simp [MappedRequirements.checkElected,roles.elected,values,need,Bind.bind,Except.bind,pure,Except.pure]⟩
end VersionWord.Joint
#print axioms VersionWord.Joint.qualifySpelling
