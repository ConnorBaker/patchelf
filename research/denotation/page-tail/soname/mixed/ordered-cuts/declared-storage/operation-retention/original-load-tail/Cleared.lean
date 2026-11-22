import Point
open Patchelf.Elf Patchelf.Elf.ClassView
namespace LoadTail

/-- On one completely clearing layer, the product's actual sparse observation
    is an empty map, and every enrolled address successfully reads zero. -/
theorem cleared (v : View) (b : ByteArray) (p : LoadPages) (s : Span)
    (limit : s.pos+s.len ≤ 256^v.format.word) (live : 0 < s.len)
    (lo : p.zeroVA.pos ≤ s.pos) (hi : s.pos+s.len ≤ p.zeroVA.pos+p.zeroVA.len)
    (r : p.readable = true) :
    objectPayload v b [p] s page = .ok (s.len,{}) ∧
    ∀ x, s.pos ≤ x → x < s.pos+s.len → point b [p] x = .ok 0 := by
  have overlap : p.zeroVA.overlaps s = true := by simp [Span.overlaps]; omega
  constructor
  · simp [objectPayload,need,limit,overlap,r,lo,hi,bind,Except.bind,pure,Except.pure]
  · intro x left right
    have hit : p.zeroVA.overlaps ⟨x,1⟩ = true := by simp [Span.overlaps]; omega
    simp [point,initialOffset,initialByte,List.foldl,hit,r,bind,Except.bind,pure,Except.pure]
end LoadTail
