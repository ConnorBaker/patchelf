import Patchelf.Elf.ClassObjects
open Patchelf.Elf Patchelf.Elf.ClassView
namespace LoadedObject

theorem fromZeroFill (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) (z : LoadPages)
    (lastLayer : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) = some z)
    (whole : (z.readable && z.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ z.zeroVA.pos+z.zeroVA.len) = true) :
    objectPayload v src ls s = .ok (s.len,none) := by
  simp [objectPayload, lastLayer, whole, Pure.pure, Except.pure]

theorem toFile_iff (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span)
    (last : LoadPages) (offset : Nat)
    (lastLayer : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) = some last)
    (notZero : (last.readable && last.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ last.zeroVA.pos+last.zeroVA.len) = false)
    (elected : pageOrigin ls s = some offset) (backed : offset + s.len ≤ src.size) :
    objectPayload v src ls s = .ok (s.len,none) ↔
      ∀ b ∈ (Span.bytes ⟨offset,s.len⟩ src).data, b = 0 := by
  have origin : v.runtimeOrigin (some ls) src s.pos s.len = .ok ⟨offset,s.len⟩ := by
    simp [View.runtimeOrigin, elected, need, backed, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [objectPayload, lastLayer, notZero, View.runtimeBytes, origin, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  change (Array.all _ _ 0 ((Span.bytes ⟨offset,s.len⟩ src).data.size) = true) ↔ _
  simpa only [beq_iff_eq] using (Array.all_eq_true_iff_forall_mem (xs := (Span.bytes ⟨offset,s.len⟩ src).data) (p := fun b => b == 0))
end LoadedObject
