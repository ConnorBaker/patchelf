import Patchelf.Elf.ClassPlacement
import Std.Tactic.Do
open Std.Do
namespace Patchelf.Elf.ClassView
def onlyOrigin (xs : Array Span) : Except String Span := do
  let #[origin] := xs | throw "ambiguous or missing LOAD backing"
  return origin
@[spec] theorem onlyOrigin_spec (xs : Array Span) (size : Nat) :
    ⦃⌜∀ s ∈ xs, s.pos+s.len ≤ size⌝⦄ onlyOrigin xs
      ⦃post⟨fun s => ⌜s.pos+s.len ≤ size⌝,fun _ => ⌜True⌝⟩⦄ := by
  obtain ⟨l⟩ := xs
  cases l with
  | nil => exact fun _ => trivial
  | cons s rest =>
    cases rest with
    | cons _ _ => exact fun _ => trivial
    | nil => exact fun hs => hs s (by simp)

@[spec] theorem need_succeeds (test : Bool) (why : String) :
    ⦃⌜True⌝⦄ need test why ⦃post⟨fun _ => ⌜test⌝,fun _ => ⌜True⌝⟩⦄ := by
  cases test <;> first | exact fun _ => rfl | exact fun _ => trivial
def View.backingStages (v : View) (fileSize : Nat) (program : Nat → Slot → Nat)
    (va size : Nat) : Except String Span := do
  let mut origins := #[]
  for i in [:v.segments.size] do
    let p := program i
    if p .kind != 1 then continue
    let covered := va ≥ p .address && va+size ≤ p .address+min (p .fileSize) (p .memorySize)
    if (Span.mk va size).overlaps ⟨p .address,p .memorySize⟩ then
      need covered "partial or zero-fill LOAD backing"
    if covered then
      let file : Span := ⟨p .offset+va-p .address,size⟩
      need (file.within fileSize) "LOAD file backing ends outside the file"
      origins := origins.push file
  onlyOrigin origins
set_option mvcgen.warning false in
theorem old_backing_bounded (v : View) (size : Nat) (p : Nat → Slot → Nat) (va n : Nat) :
    ⦃⌜True⌝⦄ v.backingWith size p va n
      ⦃post⟨fun s => ⌜s.pos+s.len ≤ size⌝,fun _ => ⌜True⌝⟩⦄ := by
  change ⦃⌜True⌝⦄ v.backingStages size p va n ⦃post⟨fun s => ⌜s.pos+s.len ≤ size⌝,fun _ => ⌜True⌝⟩⦄
  unfold View.backingStages
  mvcgen
  case inv1 => exact post⟨fun ⟨_,acc⟩ => ⌜∀ s ∈ acc, s.pos+s.len ≤ size⌝,fun _ => ⌜True⌝⟩
  all_goals mleave
  all_goals simp_all [Span.within]
  all_goals grind
theorem backing_extent {v : View} {s : Span} (read : v.backingWith size p va n = .ok s) : s.pos+s.len ≤ size := by
  have h := old_backing_bounded v size p va n
  rw [read] at h
  exact h trivial
end Patchelf.Elf.ClassView
