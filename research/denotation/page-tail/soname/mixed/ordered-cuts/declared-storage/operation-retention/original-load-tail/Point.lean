import LoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
namespace LoadTail

/-- Concrete 4 KiB activated byte; initialOffset uses this hardware page for
    its EOF bound. At another page size objectPayload accepts a separate bound. -/
def point (b : ByteArray) (layers : List LoadPages) (addr : Nat) := do
  let i ← initialOffset layers b.size addr
  return (i.bind (fun j => b[j]?)).getD 0

/-- Agreement of successful observations on an address domain. -/
def AgreeOn (s : Nat → Prop) (a b : Nat → Except String UInt8) : Prop :=
  ∀ x, s x → ∃ k, a x = .ok k ∧ b x = .ok k

theorem AgreeOn.restrict {s t : Nat → Prop} (sub : ∀ x, t x → s x)
    (h : AgreeOn s a b) : AgreeOn t a b := fun x hx => h x (sub x hx)

/-- A file/zero source distinction cannot be realized by one output origin
    shared across both activations at this VA, regardless of the backing byte. -/
theorem shared_origin {x : Nat} {a b : UInt8} (diff : a ≠ b)
    (common : initialOffset main out.size x = initialOffset opened out.size x) :
    ¬ (point out main x = .ok a ∧ point out opened x = .ok b) := by
  unfold point
  rw [common]
  rintro ⟨ha,hb⟩
  exact diff (Except.ok.inj (ha.symm.trans hb))

end LoadTail
