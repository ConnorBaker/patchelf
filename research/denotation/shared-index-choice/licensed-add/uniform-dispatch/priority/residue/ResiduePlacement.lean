import Patchelf.Elf.BootstrapPrefix

open Patchelf.Elf ClassView

namespace ResiduePlacement

/-- Largest point no higher than the bound with the specified canonical residue. -/
def last? {period : Nat} (bound : Nat) (residue : Fin period) : Option Nat :=
  if residue ≤ bound then some (residue + (bound - residue) / period * period) else none

theorem greatest {b p : Nat} (r : Fin p) (hb : r.val ≤ b) :
    ∃ x, last? b r = some x ∧ x ≤ b ∧ x % p = r ∧
      ∀ y, y ≤ b → y % p = r → y ≤ x := by
  have hr := r.isLt
  refine ⟨_, if_pos hb, ?_, by simp [Nat.mod_eq_of_lt hr], ?_⟩
  · have := Nat.div_mul_le_self (b - r) p
    omega
  · intro y hy hm
    have h := Nat.mod_add_div' y p
    rw [hm] at h
    have q : y / p ≤ (b - r) / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have := Nat.mul_le_mul_right p q
    omega

theorem no_solution {b p : Nat} (r : Fin p) (h : b < r.val) :
    last? b r = none ∧ ¬ ∃ y, y ≤ b ∧ y % p = r := by
  refine ⟨if_neg (by omega), ?_⟩
  rintro ⟨y, hy, hm⟩
  have := Nat.mod_le y p
  omega

/-- The prefix changes the two lower bounds together. All original mapped
    positions give the same relative VA, and both upper ends stay fixed. -/
theorem prefix_geometry (r : Slot → Nat) (start : Nat) (h : start ≤ r .offset)
    (hv : r .offset - start ≤ r .address) :
    let delta := r .offset - start
    let q := BootstrapPrefix.prefixField r start (r .address - delta) delta
    q .offset + q .fileSize = r .offset + r .fileSize ∧
    q .address + q .memorySize = r .address + r .memorySize ∧
    ∀ i ≥ r .offset, q .address + (i - q .offset) = r .address + (i - r .offset) := by
  dsimp [BootstrapPrefix.prefixField]
  refine ⟨by omega, by omega, ?_⟩
  intro i hi
  omega

private def rw (b : ByteArray) := do
  let v ← view b
  let i ← uniqueIndex v.segments (fun s => s.kind == 1 && s.flags == 6) "writable LOAD"
  return (v,i)

def compare (src proposal : ByteArray) : Except String (ByteArray × List Nat) := do
  let (old,j) ← rw src
  let (v,i) ← rw proposal
  let prev := old.format.field src old.format.program (old.phBase j)
  let r := v.format.field proposal v.format.program (v.phBase i)
  let some start := last? (r .offset) (Fin.ofNat 256 (prev .offset)) | throw "residue exceeds bound"
  let d := r .offset - start
  unless d ≤ r .address do throw "address underflow"
  let q := BootstrapPrefix.prefixField r start (r .address - d) d
  let keys := [Slot.offset,.address,.physicalAddress,.fileSize,.memorySize]
  let out ← keys.foldlM (fun b k => v.format.put b v.format.program (v.phBase i) k (q k)) proposal
  let (fresh,n) ← rw out
  let fields := keys.map (fresh.format.field out fresh.format.program (fresh.phBase n))
  unless fields == keys.map q do throw "LOAD readback"
  for name in [".dynamic",".dynstr"] do
    let before ← v.section proposal name
    let after ← fresh.section out name
    unless before == after && before.file.bytes proposal == after.file.bytes out do
      throw s!"changed active {name}"
  return (out, fields)

end ResiduePlacement

def main (args : List String) : IO Unit := do
  let [src,proposal,target] := args | throw (IO.userError "expected original proposal target")
  let (out,fields) ← IO.ofExcept (ResiduePlacement.compare
    (← IO.FS.readBinFile src) (← IO.FS.readBinFile proposal))
  IO.FS.writeBinFile target out
  IO.println fields
