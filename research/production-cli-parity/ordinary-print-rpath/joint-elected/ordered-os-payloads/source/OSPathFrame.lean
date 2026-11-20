import Patchelf.Elf.ClassPathSlot
import SonameProjection
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded Patchelf.Research.Soname

def osPayload (p : Segment) : Bool :=
  0x60000000 ≤ p.kind && p.kind ≤ 0x6fffffff && p.kind != 0x6474e551 && p.kind != 0x6474e552

def payloadSpans (v : View) : List Span := (v.segments.toList.filter osPayload).map (·.file)

private abbrev Payloads := Array (Nat × ByteSlice)
private def entry (src : ByteArray) (p : Segment) : Nat × ByteSlice :=
  (p.kind,src.toByteSlice p.file.pos (p.file.pos + p.file.len))

private def step (src : ByteArray) (p : Segment) (acc : Payloads) : Except String (ForInStep Payloads) := do
  if osPayload p then
    unless p.file.within src.size do throw "OS-specific program payload outside file"
    return .yield (acc.push (entry src p))
  return .yield acc

private theorem as_loop (h : view src = .ok v) :
    osPathPayloads src = forIn v.segments.toList (#[] : Payloads) (step src) := by
  simp [osPathPayloads,h]
  simp only [bind,Except.bind]
  apply congrArg (fun (f : Segment → Payloads → Except String (ForInStep Payloads)) => forIn v.segments (#[] : Payloads) f)
  funext p acc
  simp [step,osPayload,entry]

private theorem slice_bytes (src : ByteArray) (s : Span) (fit : s.within src.size = true) :
    (src.toByteSlice s.pos (s.pos+s.len)).toByteArray = s.bytes src := by
  have stop : s.pos+s.len ≤ src.size := by simpa [Span.within] using fit
  simp [Span.bytes,ByteArray.toByteSlice,ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,
    ByteSlice.stop,ByteSlice.byteArray,stop]

private theorem entry_beq (same : p.file.bytes src = p.file.bytes dst)
    (left : p.file.within src.size = true) (right : p.file.within dst.size = true) :
    (entry src p == entry dst p) = true := by
  change (p.kind == p.kind && (_ : ByteSlice).toByteArray == (_ : ByteSlice).toByteArray) = true
  rw [slice_bytes src p.file left,slice_bytes dst p.file right,same]
  simp only [beq_self_eq_true, Bool.true_and]
  cases p.file.bytes dst with | mk a => exact beq_self_eq_true a

private theorem loop_frame (src dst : ByteArray) (ps : List Segment) (a b : Payloads)
    (size : src.size = dst.size) (ab : (a == b) = true) (ba : (b == a) = true)
    (frame : ∀ p ∈ ps, osPayload p = true → p.file.within src.size = true ∧ p.file.bytes src = p.file.bytes dst) :
    ∃ x y, forIn ps a (step src) = .ok x ∧ forIn ps b (step dst) = .ok y ∧
      (x == y) = true ∧ (y == x) = true := by
  induction ps generalizing a b with
  | nil => exact ⟨a,b,rfl,rfl,ab,ba⟩
  | cons p ps ih =>
    have rest := fun q (hq : q ∈ ps) => frame q (by simp [hq])
    by_cases live : osPayload p = true
    · obtain ⟨l,kept⟩ := frame p (by simp) live
      have r : p.file.within dst.size = true := size ▸ l
      simpa [List.forIn_cons,step,live,l,r,bind,Except.bind,pure,Except.pure] using
        ih (a.push (entry src p)) (b.push (entry dst p))
          (by simp [Array.push_beq_push,ab,entry_beq kept l r])
          (by simp [Array.push_beq_push,ba,entry_beq kept.symm r l]) rest
    · simpa [List.forIn_cons,step,live,bind,Except.bind,pure,Except.pure] using ih a b ab ba rest

theorem payloads_frame (v : View) (src : ByteArray) (ws : Words) (before : view src = .ok v)
    (after : view (emit src ws) = .ok v) (licensed : Licensed src ws (payloadSpans v)) :
    ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src ws) = .ok b ∧
      (a == b) = true ∧ (b == a) = true := by
  rw [as_loop before,as_loop after]
  apply loop_frame _ _ _ _ _ (emit_size ..).symm rfl rfl
  intro p hp sel
  have mem : p.file ∈ payloadSpans v := List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,sel⟩,rfl⟩
  exact ⟨by simpa [Span.within] using (licensed.2 _ mem).1,(emit_read licensed mem).symm⟩

private theorem loop_malformed (src : ByteArray) (ps : List Segment) (acc : Payloads)
    (bad : ∃ p ∈ ps, osPayload p = true ∧ p.file.within src.size = false) :
    forIn ps acc (step src) = .error "OS-specific program payload outside file" := by
  induction ps generalizing acc with
  | nil => simp at bad
  | cons p ps ih =>
    by_cases live : osPayload p = true
    · by_cases fit : p.file.within src.size = true
      · apply (show _ = forIn ps (acc.push (entry src p)) (step src) by
          simp [List.forIn_cons,step,live,fit,bind,Except.bind,pure,Except.pure]).trans
        apply ih
        simpa [live,fit] using bad
      · simp [List.forIn_cons,step,live,fit,bind,Except.bind]
    · simp [List.forIn_cons,step,live,bind,Except.bind,pure,Except.pure]
      apply ih
      simpa [live] using bad

theorem payloads_malformed (v : View) (src : ByteArray) (header : view src = .ok v)
    (bad : ∃ p ∈ v.segments.toList, osPayload p = true ∧ p.file.within src.size = false) :
    osPathPayloads src = .error "OS-specific program payload outside file" :=
  (as_loop header).trans (loop_malformed _ _ _ bad)

def qualifyPayloadFrame (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v) :
    Except String (PLift (∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src ws) = .ok b ∧
      (a == b) = true ∧ (b == a) = true)) := do
  let ⟨f,original⟩ ← marked (identify src)
  let ⟨headerFrame⟩ ← demand (Licensed src ws (DormantFrame.footprint src f)) "changed view support"
  let ⟨licensed⟩ ← demand (Licensed src ws (payloadSpans v)) "unavailable OS-specific program payload"
  return ⟨payloads_frame v src ws header
    ((DormantFrame.view_emit_footprint src ws f original headerFrame).trans header) licensed⟩

theorem payloads_of_qualified (q : (qualifyPayloadFrame v src ws h).isOk = true) :
    ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src ws) = .ok b ∧
      (a == b) = true ∧ (b == a) = true := by
  cases e : qualifyPayloadFrame v src ws h with
  | ok p => exact p.down
  | error => simp [e,Except.isOk,Except.toBool] at q
end Patchelf.Elf.ClassView.StoredRunpath
