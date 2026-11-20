import Prefix
import Patchelf.CLI.PathOccurrences

namespace Patchelf.Elf.ClassView.MappedPathSet
/-- The publication guard constrains the *specific linked index* of each path row.
Runtime consumers project only the first zero-terminated spelling. -/
theorem linked_counted_reads (s : PathNameSource) (raw : ByteArray)
    (stored : retainsCounted s raw) (r : PathNameRole) (role : r ∈ s.linked)
    (row : (tag,index) ∈ r.rows) (path : pathTag tag) :
    (StringTable.mk r.pool).lookup index = some (InterpSection.visible raw) ∧
    (StringTable.mk r.pool).lookup index = some (raw.extract 0 (raw.data.findIdx (· == 0))) := by
  simp only [retainsCounted,Array.all_eq_true_iff_forall_mem] at stored
  have cell := stored r role (tag,index) row
  simp only [path,Bool.not_true,Bool.false_or] at cell
  have equal : r.pool.extract index (index+raw.size+1) = raw.push 0 := by
    apply ByteArray.ext
    exact eq_of_beq cell
  have read := StringTable.lookup_of_stored_bytes r.pool raw index equal
  exact ⟨read, read.trans (congrArg some (StringTable.getD_eq_findIdx raw))⟩
/-- Successful publication supplies the linked-index premise from the emitted file itself. -/
theorem checked_linked_storage {src raw proposed out : ByteArray} {source : PathNameSource}
    {force : Bool} (run : checkRaw src source raw force proposed = .ok out) :
    ∃ target, pathNameSource out = .ok (some target) ∧ retainsCounted target raw := by
  unfold checkRaw at run
  cases c : check src source (raw.extract 0 (raw.data.findIdx (· == 0))) force proposed true with
  | error e => simp [c,bind,Except.bind] at run
  | ok dst =>
    cases d : pathNameSource dst with
    | error e => simp [c,d,bind,Except.bind] at run
    | ok option =>
      cases option with
      | none => simp [c,d,bind,Except.bind,throw] at run
      | some target =>
        cases h : hasRequestRole source raw <;> cases keep : retainsCounted target raw <;>
          simp [c,d,h,keep,need,bind,Except.bind,pure,Except.pure,throw] at run
        subst out
        exact ⟨target,d,keep⟩

end Patchelf.Elf.ClassView.MappedPathSet
