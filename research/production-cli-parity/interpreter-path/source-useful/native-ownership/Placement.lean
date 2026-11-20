import Patchelf.CLI.Flags

namespace Patchelf.Research.InterpreterPlacement
open CLI Elf

/-- An overlapping source reader whose original bytes disagree with the requested
    pathname forces the production typed setter to encode through its ordinary mover. -/
theorem conflicting (opts : Options) (src path : ByteArray) (e : ElfFile) (tv : ValidElfFile)
    (srcValid : Adapter.ofElfFile e = .ok tv)
    (hidx : e.interpIdx = some i) (row : e.sections[i]? = some s)
    (reader : ∃ r ∈ interpreterProgramReads src e path, r.conflicts s.offset.val (path.push 0) = true) :
    let mask := Array.ofFn (n := e.sections.size) (fun j => j.val == i)
    let target := Adapter.applyInterp e (setInterpreterBytes tv path).interp
    let rows := updatePhdrsAfterMove target.phdrs none 0 0 target.interpIdx none target.sections
    interpreterMove src e path = some mask ∧
    interpreterBytes opts src e path = .ok (encodeWith opts.pageSize {target with phdrs := rows} (some mask)) := by
  have move : interpreterMove src e path = some (Array.ofFn (n := e.sections.size) (fun j => j.val == i)) := by
    simp [interpreterMove, hidx, row, -Array.any_eq_true, Array.any_eq_true', reader]
  exact ⟨move, by simp [interpreterBytes, srcValid, move, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]⟩

#print axioms conflicting
end Patchelf.Research.InterpreterPlacement
