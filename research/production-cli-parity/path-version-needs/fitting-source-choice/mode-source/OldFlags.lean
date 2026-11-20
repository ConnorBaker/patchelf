import OldSource
import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OriginalComparison
theorem flagSource (s : Source opts st.bytes text st.parsed.elf)
    (clear : st.notes = none)
    (chosen :
      let rows := (st.parsed.elf.dynamic.getD #[]).filter (·.isRpathish)
      let mode := if opts.forceRpath then DynTag.rpath else .runpath
      (decide (rows.size > 1) || rows.any fun r => r.tag != mode &&
        (st.parsed.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size)) = true) :
    flagPathResult opts st text = .ok (.bytes (StoredNeeded.emit st.bytes s.words)) := by
  unfold flagPathResult
  simp only [clear,chosen,↓reduceIte]
  exact (fromOriginal s).1
#print axioms flagSource
end OriginalComparison
