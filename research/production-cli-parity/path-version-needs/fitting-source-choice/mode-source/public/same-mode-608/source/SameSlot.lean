import OldFlags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded
namespace OriginalComparison

private theorem copy_original (src : ByteArray) (span : Span)
    (fits : span.pos+span.len ≤ src.size) : oneCopy src span.pos (span.bytes src) = src := by
  have size : (span.bytes src).size = span.len := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fits]
    omega
  simp only [oneCopy,ByteArray.copySlice_eq_append,ByteArray.size_data,Nat.zero_add,Nat.sub_zero,size,
    Nat.min_eq_left (show span.len ≤ src.size-span.pos by omega)]
  rw [show (span.bytes src).extract 0 span.len = span.bytes src by rw [← size]; exact ByteArray.extract_zero_size]
  simp only [Nat.min_self]
  change src.extract 0 span.pos ++ src.extract span.pos (span.pos+span.len) ++ src.extract (span.pos+span.len) src.size = src
  rw [ByteArray.extract_append_extract]
  simp only [Nat.zero_min,Nat.max_eq_right (show span.pos ≤ span.pos+span.len by omega)]
  rw [ByteArray.extract_append_extract]
  simp [Nat.max_eq_right fits]


/-- Additional assignments which merely reproduce their original source bytes. -/
theorem emit_original (src : ByteArray) (ws : Words)
    (source : ∀ w ∈ ws, w.1.pos+w.1.len ≤ src.size ∧ w.2 = w.1.bytes src) :
    emit src ws = src := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h := source w (by simp)
    simp only [emit,List.foldr_cons]
    rw [show ws.foldr (fun (s,b) dest => oneCopy dest s.pos b) src = src from
      ih (fun q hq => source q (by simp [hq])),h.2]
    exact copy_original src w.1 h.1

end OriginalComparison

namespace OriginalComparison
structure SameSlot (s : Source opts src text e) where
  first : (e.dynstr.any (·.bytes.isEmpty) || (e.dynamic.getD #[]).any
    (fun row => row.tag == .strsz && row.value == 0)) = false
  single : (e.dynamic.getD #[]).filter (·.isRpathish) = #[s.row]
  mode : s.row.tag = (if opts.forceRpath then .rpath else .runpath)
  changed : (s.old == text) = false
  dynamic : s.v.dynamic.isSome = true
  fits : text.size ≤ s.slot.stop
  tags : s.slot.tags = [if opts.forceRpath then 15 else 29]
  tail : Words
  schedule : s.words = (s.slot.span,s.slot.bytes)::tail
  original : ∀ w ∈ tail, w.2 = w.1.bytes src

theorem SameSlot.output {s : Source opts src text e} (p : SameSlot s) :
    emit src s.words = emit src [(s.slot.span,s.slot.bytes)] := by
  have tail : emit src p.tail = src := emit_original _ _ (fun w hw =>
    ⟨(s.license.1 w (by rw [p.schedule]; exact List.mem_cons_of_mem _ hw)).1,p.original w hw⟩)
  rw [p.schedule]
  change oneCopy (emit src p.tail) _ _ = oneCopy src _ _
  rw [tail]

theorem SameSlot.rowResult {s : Source opts src text e} (p : SameSlot s) :
    replacePathRowsBytes opts src e text = .ok (.bytes (emit src s.words)) := by
  simp only [replacePathRowsBytes,p.first,Bool.false_eq_true,↓reduceIte,s.poolOK,bind,Except.bind,
    withVersionPath,s.noDefs,Bool.false_eq_true,↓reduceIte,p.single]
  simp [runDynChoice,s.validate,realizePathSlot,s.selected,p.fits,p.tags,p.mode,s.poolAt,s.previous,p.changed,SameSlot.output p, pure,Except.pure]
  have yes := p.dynamic
  split <;> split at * <;> simp_all
end OriginalComparison

namespace OriginalComparison
theorem SameSlot.flagResult {s : Source opts st.bytes text st.parsed.elf} (p : SameSlot s)
    (clear : st.notes = none) :
    flagPathResult opts st text = .ok (.bytes (emit st.bytes s.words)) := by
  simpa [flagPathResult,clear,p.single,p.mode] using p.rowResult
end OriginalComparison
