import Patchelf.Elf.SourceInsertion.Frame
import Patchelf.Elf.MappedRequirements
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace ModeObjects
abbrev physical (src : ByteArray) (ws : Words) (s : Span) := Licensed src ws [s]

private theorem origin_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,emit_size]
  split <;> rfl

def VirtualFrame (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (a n : Nat) : Prop :=
  match v.runtimeOrigin (some ls) src a n with
  | .ok area => physical src ws area
  | .error _ => ∀ i : Fin n, ∀ p, initialOffset ls src.size (a+i.val) = .ok (some p) → physical src ws ⟨p,1⟩

private theorem byte_eq (ok : physical src ws ⟨p,1⟩) : (emit src ws)[p]? = src[p]? := by
  have mem : (⟨p,1⟩ : Span) ∈ [⟨p,1⟩] := by simp
  exact (Span.mk p 1).byte_congr (emit_read ok mem) (ok.2 _ mem).1 (by simp) 0 (by change 0 < 1; decide)

theorem virtual_eq (h : VirtualFrame src ws v ls a n) :
    v.runtimeBytes (some ls) (emit src ws) a n = v.runtimeBytes (some ls) src a n := by
  unfold VirtualFrame at h
  simp only [View.runtimeBytes,origin_eq,emit_size]
  cases hr : v.runtimeOrigin (some ls) src a n with
  | ok area => simp only [hr] at h; simp only [emit_read (s := area) h (by simp)]
  | error e =>
    simp only [hr] at h
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
    congr 1
    funext x
    congr 1
    apply List.forIn'_congr rfl rfl
    intro i inside acc
    have lt : i < n := by simpa using inside
    dsimp only
    cases hi : initialOffset ls src.size (a+i) with
    | error => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some p => simp only [bind,Except.bind,Option.bind]; rw [byte_eq (h ⟨i,lt⟩ p hi)]
def protectedRead (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    Except String {b // v.runtimeBytes (some ls) src a n=.ok b ∧
      v.runtimeBytes (some ls) (emit src ws) a n=.ok b} := do
  let keep ← (show Except String (PLift (VirtualFrame src ws v ls a n)) from do
    match h : v.runtimeOrigin (some ls) src a n with
    | .ok area =>
      if good : physical src ws area then return ⟨by simpa [VirtualFrame,h] using good⟩
      throw "original runtime file interval conflicts"
    | .error _ =>
      let safe (i : Fin n) := match initialOffset ls src.size (a+i.val) with
        | .ok (some p) => decide (physical src ws ⟨p,1⟩)
        | _ => true
      if good : ∀ i, safe i = true then
        return ⟨by
          simp only [VirtualFrame,h]
          intro i p seen
          have ok := good i
          simpa [safe,seen] using ok⟩
      throw "original mapped byte conflicts")
  match seen : v.runtimeBytes (some ls) src a n with
  | .ok b => return ⟨b,rfl,(virtual_eq keep.down).trans seen⟩
  | .error why => throw why
end ModeObjects
#print axioms ModeObjects.virtual_eq
