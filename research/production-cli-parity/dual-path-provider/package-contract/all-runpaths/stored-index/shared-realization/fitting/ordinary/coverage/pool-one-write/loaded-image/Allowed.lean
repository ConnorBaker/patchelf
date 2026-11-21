import ByteFrame
open Patchelf Elf ClassView
namespace LoadedFrame

/-- Outside the permitted addresses retain every byte. At an overlapping enrolled address require the same value. -/
theorem objectOn {v v' : View} {a b : ByteArray} {ls rs : List LoadPages} {s : Span}
    (permit : Nat → Prop)
    (outside : ∀ x, ¬permit x → readByte a ls x = readByte b rs x)
    (overlap : ∀ i < s.len, permit (s.pos+i) → readByte a ls (s.pos+i) = readByte b rs (s.pos+i))
    (ha : v.runtimeOrigin (some ls) a s.pos s.len = .error whyA)
    (hb : v'.runtimeOrigin (some rs) b s.pos s.len = .error whyB)
    (bounds : (decide (s.pos+s.len ≤ 256^v.format.word) && decide (s.len ≤ a.size)) =
      (decide (s.pos+s.len ≤ 256^v'.format.word) && decide (s.len ≤ b.size)))
    (za : (ls.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s).any
      (fun p => p.readable && p.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ p.zeroVA.pos+p.zeroVA.len) = false)
    (zb : (rs.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s).any
      (fun p => p.readable && p.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ p.zeroVA.pos+p.zeroVA.len) = false) :
    objectPayload v a ls s = objectPayload v' b rs s := by
  have values := fallback ha hb bounds (fun i hi => by
    by_cases h : permit (s.pos+i)
    · exact overlap i hi h
    · exact outside _ h)
  unfold objectPayload
  cases ea : ls.reverse.find? _ <;> cases eb : rs.reverse.find? _ <;>
    simp_all only [Option.any_some,Option.any_none,Bool.false_eq_true,if_false]
end LoadedFrame
