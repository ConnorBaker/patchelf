import Patchelf.CLI.Flags
open Patchelf Elf ClassView
namespace ModeCommand
private theorem idle (xs : List α) (f : α → β → Except String (ForInStep β))
    (a : β) (step : ∀ x∈xs, ∀ z, f x z=.ok (.yield z)) : forIn xs a f=.ok a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons,step x (by simp),bind,Except.bind]
    exact ih a (fun y hy => step y (by simp [hy]))

def selectedOS (p : Segment) :=
  0x60000000 ≤ p.kind && p.kind ≤ 0x6fffffff && p.kind != 0x6474e551 && p.kind != 0x6474e552

/-- Initial supported profile with no OS-content payloads, excluding STACK/RELRO. -/
theorem os_empty (seen : view src=.ok v) (none_ : ∀ p∈v.segments, selectedOS p=false) :
    osPathPayloads src=.ok #[] := by
  simp only [osPathPayloads,seen,bind,Except.bind]
  rw [←Array.forIn_toList]
  rw [idle _ _ #[] (by
    intro p hp z
    have h := none_ p (Array.mem_toList_iff.mp hp)
    change (if selectedOS p then _ else _)=_
    rw [h]
    rfl)]
  rfl
end ModeCommand
