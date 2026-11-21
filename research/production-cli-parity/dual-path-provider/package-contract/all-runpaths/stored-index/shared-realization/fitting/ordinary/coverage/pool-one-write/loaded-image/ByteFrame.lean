import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView
namespace LoadedFrame

def readByte (file : ByteArray) (ls : List LoadPages) (va : Nat) : Except String UInt8 := do
  let origin ← initialOffset ls file.size va
  return (origin.bind (file[·]?)).getD 0

theorem fallback {v v' : View} {a b : ByteArray} {ls rs : List LoadPages} {s : Span}
    (ha : v.runtimeOrigin (some ls) a s.pos s.len = .error whyA)
    (hb : v'.runtimeOrigin (some rs) b s.pos s.len = .error whyB)
    (bounds : (decide (s.pos+s.len ≤ 256^v.format.word) && decide (s.len ≤ a.size)) =
      (decide (s.pos+s.len ≤ 256^v'.format.word) && decide (s.len ≤ b.size)))
    (frame : ∀ i < s.len, readByte a ls (s.pos+i) = readByte b rs (s.pos+i)) :
    v.runtimeBytes (some ls) a s.pos s.len = v'.runtimeBytes (some rs) b s.pos s.len := by
  simp only [View.runtimeBytes,ha,hb,bounds,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  congr 1
  funext x
  congr 1
  apply List.forIn'_congr rfl rfl
  intro i hi acc
  have h := frame i (by simpa using hi)
  unfold readByte at h
  cases ea : initialOffset ls a.size (s.pos+i) <;> cases eb : initialOffset rs b.size (s.pos+i) <;>
    simp_all [bind,Except.bind,pure,Except.pure]
end LoadedFrame
