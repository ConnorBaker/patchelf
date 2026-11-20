import CacheOutput
import OSPathFrame
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases.OS
open StoredRunpath
abbrev Keys := List (Nat × Span)
abbrev Values := Array (Nat × ByteSlice)
def keys (v : View) : Keys := (v.segments.toList.filter osPayload).map fun p => (p.kind,p.file)
def read (src : ByteArray) : Keys → Values → Except String Values
  | [], a => .ok a
  | (k,s) :: xs,a => if s.within src.size then
      read src xs (a.push (k,src.toByteSlice s.pos (s.pos+s.len)))
    else .error "OS-specific program payload outside file"
private def entry (src : ByteArray) (p : Segment) : Nat × ByteSlice :=
  (p.kind,src.toByteSlice p.file.pos (p.file.pos + p.file.len))

private def step (src : ByteArray) (p : Segment) (acc : Values) : Except String (ForInStep Values) := do
  if osPayload p then
    unless p.file.within src.size do throw "OS-specific program payload outside file"
    return .yield (acc.push (entry src p))
  return .yield acc

private theorem as_loop (h : view src = .ok v) :
    osPathPayloads src = forIn v.segments.toList (#[] : Values) (step src) := by
  simp [osPathPayloads,h]
  simp only [bind,Except.bind]
  apply congrArg (fun (f : Segment → Values → Except String (ForInStep Values)) => forIn v.segments (#[] : Values) f)
  funext p acc
  simp [step,osPayload,entry]

theorem elected (h : view src = .ok v) : osPathPayloads src = read src (keys v) #[] := by
  rw [as_loop h]
  unfold keys
  generalize v.segments.toList = xs
  generalize (#[] : Values) = a
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    cases sel : osPayload p <;> cases fit : p.file.within src.size <;>
      simp [List.forIn_cons,step,entry,sel,fit,read,bind,Except.bind,pure,Except.pure,ih]
private theorem bytes (src : ByteArray) (s : Span) (fit : s.pos+s.len ≤ src.size) :
    (src.toByteSlice s.pos (s.pos+s.len)).toByteArray = s.bytes src := by
  simp [Span.bytes,ByteArray.toByteSlice,ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,
    ByteSlice.stop,ByteSlice.byteArray,fit]
theorem frame (src : ByteArray) (ws : Words) (xs : Keys) (a b : Values)
    (ok : (a == b) = true) (licensed : ∀ x ∈ xs, Licensed src ws [x.2]) :
    ∃ u v, read src xs a = .ok u ∧ read (emit src ws) xs b = .ok v ∧ (u == v) = true := by
  induction xs generalizing a b with
  | nil => exact ⟨a,b,rfl,rfl,ok⟩
  | cons x xs ih =>
    obtain ⟨k,s⟩ := x
    have lic := licensed (k,s) (by simp)
    have stop : s.pos+s.len ≤ src.size := (lic.2 s (by simp)).1
    have fit : s.within src.size = true := by simpa [Span.within] using stop
    have payload : ((k,src.toByteSlice s.pos (s.pos+s.len)) ==
        (k,(emit src ws).toByteSlice s.pos (s.pos+s.len))) = true := by
      change (k == k && (_ : ByteSlice).toByteArray == (_ : ByteSlice).toByteArray) = true
      rw [bytes _ _ stop, bytes _ _ (by simpa using stop),emit_read lic (s:=s) (by simp)]
      cases s.bytes src with | mk st => simp
    simpa [read,fit] using ih (a.push (k,src.toByteSlice s.pos (s.pos+s.len)))
      (b.push (k,(emit src ws).toByteSlice s.pos (s.pos+s.len)))
      (by simp [Array.push_beq_push,ok,payload]) (fun y hy => licensed y (by simp [hy]))
theorem fromPlan (q : FullOutput src text pe dest files)
    (same : keys q.b.old = keys q.b.v)
    (lic : ∀ x ∈ keys q.b.old, Licensed src (q.a.f.plan.words ++ q.b.x.val) [x.2]) :
    ∃ u v, osPathPayloads src = .ok u ∧ osPathPayloads (emit (emit src q.b.x.val) q.a.f.plan.words) = .ok v ∧ (u == v) = true := by
  rw [elected q.b.source,elected q.noteWords.values.1,← same,emit_join]
  exact frame _ _ _ _ _ rfl lic
deriving instance DecidableEq for Span
def qualify (q : FullOutput src text pe dest files) : Option (PLift
    (∃ u v, osPathPayloads src = .ok u ∧ osPathPayloads (emit (emit src q.b.x.val) q.a.f.plan.words) = .ok v ∧ (u == v) = true)) := do
  if h : keys q.b.old = keys q.b.v ∧ ∀ x ∈ keys q.b.old, Licensed src (q.a.f.plan.words ++ q.b.x.val) [x.2] then
    return ⟨fromPlan q h.1 h.2⟩
  none
end Patchelf.Elf.ResolutionCache.Phases.OS
