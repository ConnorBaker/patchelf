import ModelOwnership
import MovedParse
open Patchelf.Elf Patchelf.Elf.Encoder FileTrailer
namespace FixedOrigin
private def guard (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

/-- Both branches of the production tail-extension decision, calculated before encoding. -/
def ExtentSafe (old t : ElfFile) (n : Nat) (own : Ownership) (size : Nat) : Prop :=
  own.stop ≤ size ∨ own.recordsEnd ≤ size ∧ own.stop ≤ n ∧ backedTail old t size own.stop = true

instance : Decidable (ExtentSafe old t n own size) := by unfold ExtentSafe; infer_instance

structure OwnedModel (t : ElfFile) : Type where
  valid : t.IsValid
  pre : EncodePreconditions t

def readOwnedModel (t : ElfFile) : Except String (OwnedModel t) := do
  let ⟨valid⟩ ← guard t.IsValid "planned ELF validity"
  let ⟨coh⟩ ← guard t.dynStrszCoherent "planned DT_STRSZ coherence"
  let ⟨apart⟩ ← guard t.spliceRegionsDisjoint "overlapping planned splice regions"
  let ⟨pre⟩ ← VersionSupport.MovedParse.encoding? t (syncDtStrszInFile_eq_id t coh) apart
  return ⟨valid,pre⟩

theorem OwnedModel.reopen (m : OwnedModel t) : parse (encodeBody t) = .ok ⟨t,m.valid⟩ ∧
    ownership (encodeBody t) t = plannedOwnership t := reopenOwnership m.valid m.pre

theorem OwnedModel.safe (m : OwnedModel t) (h : ExtentSafe old t n (plannedOwnership t) (encodedFileSize t)) :
    ExtentSafe old t n (ownership (encodeBody t) t) (encodeBody t).size := by
  rwa [m.reopen.2,encodeBody_size_eq]
end FixedOrigin
#print axioms FixedOrigin.OwnedModel.safe
