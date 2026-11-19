import Owners

namespace Patchelf.Research.SourceStage
open Elf ClassView

instance freeOwnersDecidable (v : View) (src : ByteArray) (ds : Nat) :
    Decidable (FreeOwners v src ds) := by
  unfold FreeOwners
  infer_instance

/-- The witness is usable with any staged bytes and any placement of this selected owner. -/
def admit (v : View) (src : ByteArray) (ds : Nat) : Except String (PLift (FreeOwners v src ds)) :=
  if h : FreeOwners v src ds then .ok ⟨h⟩ else .error "source symbol table is partial or refers to moved pool"

theorem admitted_iff (v : View) (src : ByteArray) (ds : Nat) :
    (admit v src ds).isOk = true ↔ FreeOwners v src ds := by
  by_cases h : FreeOwners v src ds <;> simp [admit,h,Except.isOk,Except.toBool]

def certifiedNoWrite (v : View) (src staged : ByteArray) (m : Move) :
    Except String {out : ByteArray // transportOwners v src staged #[m] = .ok out ∧ out = staged} := do
  let source ← admit v src m.index
  return ⟨staged,transport_free v src staged m source.down,rfl⟩

end Patchelf.Research.SourceStage
