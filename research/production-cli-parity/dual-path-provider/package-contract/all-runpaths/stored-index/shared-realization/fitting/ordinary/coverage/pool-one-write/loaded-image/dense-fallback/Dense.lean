import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace LoadedPrototype
def atByte (src : ByteArray) (ls : List LoadPages) (va : Nat) : Except String UInt8 := do
  return ((← initialOffset ls src.size va).bind (src[·]?)).getD 0

def collect (n : Nat) (read : Fin n → Except String UInt8) : Except String ByteArray := do
  let mut out := ByteArray.empty
  for h : i in [:n] do out := out.push (← read ⟨i,h.2.1⟩)
  return out

def bytes (v : View) (world : Option (List LoadPages)) (bs : ByteArray) (addr size : Nat) : Except String ByteArray := do
  match v.runtimeOrigin world bs addr size with
  | .ok area => return area.bytes bs
  | .error why =>
    let some layers := world | throw why
    need (addr+size ≤ 256^v.format.word && size ≤ bs.size) "unsupported i386 runtime extent"
    collect size fun i => atByte bs layers (addr+i)

theorem same (v : View) (w) (bs) (a n) : v.runtimeBytes w bs a n = bytes v w bs a n := by
  unfold View.runtimeBytes bytes
  cases v.runtimeOrigin w bs a n with
  | ok => rfl
  | error e =>
    cases w with
    | none => rfl
    | some ls =>
      dsimp only
      congr 1; funext x
      simp only [collect,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn'_eq_forIn'_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
      congr 1
      apply List.forIn'_congr rfl rfl
      intro i hi acc
      cases h : initialOffset ls bs.size (a+i) <;> simp [atByte,h,bind,Except.bind,pure,Except.pure]


theorem fallback {v v' : View} {a b : ByteArray} {ls rs : List LoadPages} {s : Span}
    (ha : v.runtimeOrigin (some ls) a s.pos s.len = .error whyA)
    (hb : v'.runtimeOrigin (some rs) b s.pos s.len = .error whyB)
    (bounds : (decide (s.pos+s.len ≤ 256^v.format.word) && decide (s.len ≤ a.size)) =
      (decide (s.pos+s.len ≤ 256^v'.format.word) && decide (s.len ≤ b.size)))
    (frame : ∀ i < s.len, atByte a ls (s.pos+i) = atByte b rs (s.pos+i)) :
    v.runtimeBytes (some ls) a s.pos s.len = v'.runtimeBytes (some rs) b s.pos s.len := by
  rw [same,same]
  simp only [bytes,ha,hb,bounds]
  rw [show (fun i : Fin s.len => atByte a ls (s.pos+i)) = (fun i : Fin s.len => atByte b rs (s.pos+i)) from funext fun (i : Fin s.len) => frame i i.isLt]
end LoadedPrototype
