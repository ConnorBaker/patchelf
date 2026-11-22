import ClassEarlier
open Patchelf Elf ClassView CLI Moved.Publication
namespace WinningValidity
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] validateBytes parse pathNameSource MappedPathSet.cleanup restorePathOutput flagRunActions
def Ensures (x : IO α) (P : α → Prop) := ∀ w u y, x w = .ok y u → P y
theorem thenP {x : IO α} (f : α → IO β) {P} (k : ∀ a, Ensures (f a) P) : Ensures (x >>= f) P := by
  intro w u y h
  change EST.bind x f w = _ at h
  cases eq : x w <;> simp only [EST.bind,eq] at h
  · exact k _ _ _ _ h
  · contradiction
theorem pureP {a : α} (p : P a) : Ensures (pure a) P := by
  intro w u y h
  cases h
  exact p
private theorem finish (src out : ByteArray) : Ensures (do
    if out != src then
      if let .error e := validateBytes out then throw (IO.userError s!"validate: {e.message}")
    return out) (fun v => v = src ∨ validateBytes v = .ok ()) := by
  intro w u y h
  by_cases eq : out = src
  · subst out; simp at h; cases h; exact .inl rfl
  · have diff : (out != src) = true := by
      simpa using eq
    cases valid : validateBytes out with
    | ok x => cases x; simp only [diff,valid,if_true] at h; cases h; exact .inr valid
    | error => simp only [diff,valid,if_true] at h; contradiction

theorem ordinary (a : FlagArgs) (noRemove : a.has "--remove-rpath" = false) (cfg : Options) (src : ByteArray) (keep : Bool) (pe : ParsedElf) :
    Ensures (ordinaryPathBody a cfg src keep pe) (fun out => out = src ∨ validateBytes out = .ok ()) := by
  unfold ordinaryPathBody
  apply thenP
  intro z
  apply thenP
  intro restored
  dsimp only
  generalize ek : (fun out : ByteArray => _) = k
  have hk (out) : Ensures (k out) (fun v => v = src ∨ validateBytes v = .ok ()) := by
    rw [←ek]
    try dsimp only
    simp only [noRemove,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    apply thenP
    intro _
    cases z.snd.notes <;> apply thenP <;> intro <;> exact finish src out
  cases keep with
  | false => exact thenP k hk
  | true =>
    simp only [if_true]
    split
    · exact thenP k hk
    · apply thenP
      intro roles
      cases roles <;> exact thenP k hk
