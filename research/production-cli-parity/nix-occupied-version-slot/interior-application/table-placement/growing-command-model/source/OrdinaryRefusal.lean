import RejectGap
import OrdPlacements
open Patchelf.Elf Patchelf.CLI Encoder FileTrailer
namespace FixedOrigin
open VersionSupport.MovedPool
private def guardFact (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def collision (src : ByteArray) (e t : ElfFile) (r : Interval) (k : Nat)
    (body : (split src e).body = src) (single : gaps src e = #[r]) :
    Except String (Collision src e t r k) := do
  let m ← readOwnedModel t
  let n := encodedFileSize t
  let own := plannedOwnership t
  let ⟨room⟩ ← guardFact (r.stop ≤ src.size ∧ r.stop ≤ n ∧ r.start ≤ k ∧ k < r.stop ∧ own.stop ≤ n) "ordinary overlapping byte outside the modeled image"
  let ⟨hit⟩ ← guardFact (own.ranges.any (fun s => r.start < s.stop && s.start < r.stop) = true) "ordinary leaves the original hole free"
  let ⟨diff⟩ ← guardFact (Reader.readU8 src k ≠ Payload.plannedByte t k) "planned ordinary byte agrees"
  return ⟨m,body,single,⟨room.1,room.2.1⟩,⟨room.2.2.1,room.2.2.2.1⟩,room.2.2.2.2,hit,diff⟩

def ruleOutOrdinary (src : ByteArray) (e edited : ElfFile) (page : Option Nat) (gapOffset : Nat) :
    Except String (PLift (∀ ps, ¬ ChoiceMeaning src e ps (encodeEditWith page e edited (some src)))) := do
  let ⟨body⟩ ← guardFact ((split src e).body = src) "separate original trailer"
  match gs : gaps src e with
  | #[r] =>
    let compact ← collision src e (planned page src e edited false) r (r.start+gapOffset) body gs
    let shared ← collision src e (planned page src e edited true) r (r.start+gapOffset) body gs
    return ⟨fun ps => by
      obtain ⟨s,h⟩ := placed_bytes page src e edited
      rw [h]
      cases s
      · exact compact.refutes
      · exact shared.refutes⟩
  | _ => throw "expected one nonzero original hole"

attribute [local irreducible] encodeEditWith preparePathTable encodeWithTable restore pathProgramPayloads parse split hasData
set_option linter.unusedSimpArgs false in
theorem choose_prepared (opts : Options) (src : ByteArray) (e edited : ElfFile)
    (holes : (gaps src e).isEmpty = false) (read : pathProgramPayloads src e = .ok ps)
    (plan : preparePathTable opts.pageSize e edited = .ok t)
    (fail : ¬ ChoiceMeaning src e ps (encodeEditWith opts.pageSize e edited (some src)))
    (good : ChoiceMeaning src e ps (encodeBody t)) :
    encodePathEditWith opts src e edited (some src) = encodeBody t := by
  have no := mt checks_iff.mp fail
  have keep := checks_iff.mpr good
  unfold checks gaps at no keep
  unfold gaps at holes
  simp only [encodePathEditWith,holes,read,plan,Bool.false_eq_true,↓reduceIte]
  simp at no keep ⊢ <;> simp_all
end FixedOrigin
#print axioms FixedOrigin.ruleOutOrdinary
