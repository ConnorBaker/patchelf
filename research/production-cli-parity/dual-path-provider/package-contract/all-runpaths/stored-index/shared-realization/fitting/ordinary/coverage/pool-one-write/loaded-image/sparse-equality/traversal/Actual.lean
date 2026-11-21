import RawBridge
import Refines
open Patchelf Elf ClassView
namespace ObjectBlocks

theorem produced (out : objectPayload v src ls s = .ok p) :
    ∃ q, traverse v src ls s (blockConsumer s.len) = .ok q ∧ p = (s.len,q.val) := by
  rw [raw_blocks] at out
  cases c : traverse v src ls s (blockConsumer s.len) with
  | error e => rw [c] at out; contradiction
  | ok q => rw [c] at out; exact ⟨q,rfl,(Except.ok.inj out).symm⟩

theorem actual_reads (out : objectPayload v src ls s = .ok p) (inside : i < s.len) :
    .ok ((value p i).getD 0) = LoadedFrame.readByte src ls (s.pos+i) := by
  obtain ⟨q,t,rfl⟩ := produced out
  exact reads _ _ _ _ inside t

theorem actual_equality (source : objectPayload v src ls s = .ok p)
    (target : objectPayload w dst rs t = .ok q) :
    (p == q) = true ↔ s.len = t.len ∧ ∀ i < s.len,
      LoadedFrame.readByte src ls (s.pos+i) = LoadedFrame.readByte dst rs (t.pos+i) := by
  obtain ⟨a,ts,rfl⟩ := produced source
  obtain ⟨b,tt,rfl⟩ := produced target
  exact retained _ _ _ _ _ _ _ _ ts tt
end ObjectBlocks
