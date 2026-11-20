import PathStrings
import RewriteRange
import VerdefNames
import VerdefSlot
namespace Patchelf.Research.VerdefPath
open Elf ClassView

structure ReadResources (a : Input) (src text : ByteArray) : Prop where
  file : a.pool.file.pos+a.pool.file.len ≤ src.size
  safe : StringTable.NoNullBytes text
  refs : refStrings (a.strings src) a.active = .ok a.refs
  offsets : ∀ row ∈ a.active, stringTag row.1 = true →
    if row.1 = a.oldTag src then row.2 = a.start src else a.hits src row.2 = false

/-- Source qualifications yield the actual fitting writer's complete local
    observation. The old occurrence's newly terminated byte demonstrably changes. -/
theorem range_reads (a : Input) (src text : ByteArray) (force : Bool)
    (g : Gates a src text force) (r : ReadResources a src text) :
    let out := a.output src text
    let lo := (a.window src).pos
    out.size = src.size ∧ (∀ j, j < lo ∨ lo+a.old.size < j → out[j]? = src[j]?) ∧
    (StringTable.mk (a.pool.file.bytes out)).lookup (a.start src) = some text ∧
    out[lo+text.size]? ≠ src[lo+text.size]? ∧
    refStrings (a.pool.file.bytes out) a.active = .ok (a.refs.map (editedRef (a.oldTag src) text)) ∧
    ∀ off name, (off,name) ∈ a.defs.names → (StringTable.mk (a.strings src)).lookup off = some name →
      (StringTable.mk (a.pool.file.bytes out)).lookup off = some name := by
  intro out lo
  have ps : (a.strings src).size = a.pool.file.len := by
    simp only [Input.strings,Span.bytes,ByteArray.size_extract]; have file := r.file; omega
  obtain ⟨bound,_,_,prior⟩ := lookup_support g.original
  rw [ps] at bound
  have strict := g.shorter
  have here : lo = a.pool.file.pos+a.start src := rfl
  have endIn : lo+a.old.size < src.size := by have file := r.file; omega
  have fits : text.size ≤ lo+a.old.size-lo := by omega
  have size : out.size = src.size := rewrite_size src text lo _ (by omega) endIn fits
  have frame (j : Nat) (outside : j < lo ∨ lo+a.old.size < j) : out[j]? = src[j]? :=
    rewrite_outside src text lo _ j (by omega) endIn fits outside
  have spells := changed_lookup (out := out) (text := text) a.pool.file (a.start src) (size ▸ r.file)
    (by omega) r.safe (fun j hj => rewrite_fresh src text lo _ j (by omega) endIn fits hj)
    (rewrite_nul src text lo _ (by omega) endIn fits)
  have away (off : Nat) (name : ByteArray) (read : (StringTable.mk (a.strings src)).lookup off = some name)
      (clean : a.hits src off = false) : (StringTable.mk (a.pool.file.bytes out)).lookup off = some name := by
    apply pool_lookup_frame a.pool.file (a.start src) (a.stop src) off r.file size _ read
    · apply outside_string read
      simpa [Input.hits] using clean
    · intro j hj; apply frame; simp only [Input.stop] at hj; omega
  have names (off name) (member : (off,name) ∈ a.defs.names) (read : (StringTable.mk (a.strings src)).lookup off = some name) :
      (StringTable.mk (a.pool.file.bytes out)).lookup off = some name := by
    have clear := g.names
    obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem member
    have each : ∀ i (hi : i < a.defs.names.size), a.hits src (a.defs.names[i]'hi).1 = false := by simpa using clear
    have h := each i hi
    rw [eq] at h
    exact away off name read h
  have notZero : src[lo+text.size]? ≠ some 0 := by
    have h := prior (a.start src+text.size) (by omega) (by omega)
    rw [show a.strings src = a.pool.file.bytes src from rfl,
      pool_byte a.pool.file r.file _ (by omega),←Nat.add_assoc] at h
    exact h
  refine ⟨size,frame,spells,(rewrite_changed_occurrence src text lo _ (by omega) endIn fits notZero),?_,names⟩
  apply references_after _ _ r.refs
  intro row mem isRef name read
  have offset := r.offsets row mem isRef
  by_cases selected : row.1 = a.oldTag src
  · simp only [selected,ite_true] at offset
    simp only [selected,beq_self_eq_true,ite_true,offset]; exact spells
  · simp only [selected,ite_false] at offset
    have no : (row.1 == a.oldTag src) = false := beq_eq_false_iff_ne.mpr selected
    simp only [no,Bool.false_eq_true,ite_false]
    exact away _ _ read offset

end Patchelf.Research.VerdefPath
