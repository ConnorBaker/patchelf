import LayoutPhases
import PlanOps
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded Reader

structure Geometry where
  off : Nat
  len : Nat
  ph : Nat
  sh : Nat
  phdrs : Array ByteArray
  indices : Array (Option Nat)

def geometry (src : ByteArray) (e : ElfFile) (n : Nat) (rt : Option RuntimeCacheNote) :=
  select src e n rt fun off len ph sh phdrs indices => pure (Geometry.mk off len ph sh phdrs indices)

theorem if_bind (h : Prop) [Decidable h] (a b : Except String α) (k : α → Except String β) :
    (if h then a else b) >>= k = (if h then a >>= k else b >>= k) := by split <;> rfl

theorem select_geometry (src : ByteArray) (e : ElfFile) (n : Nat) (rt : Option RuntimeCacheNote)
    (k : Nat → Nat → Nat → Nat → Array ByteArray → Array (Option Nat) → Except String α) :
    select src e n rt k = (geometry src e n rt >>= fun g => k g.off g.len g.ph g.sh g.phdrs g.indices) := by
  cases h : e.sections[n]? <;> simp [geometry,select,h,if_bind,bind_assoc]
  split <;> rfl

abbrev Bounded (src : ByteArray) := { ws : Words // ∀ w ∈ ws, w.1.pos+w.2.size ≤ src.size ∧ w.1.len=w.2.size }

def empty (src : ByteArray) : Bounded src := ⟨[],by simp⟩
def put (src : ByteArray) (x : Bounded src) (off : Nat) (b : ByteArray) : Bounded src :=
  ⟨push src.size x.val off b, by
    intro w member
    unfold push at member
    split at member
    next fit =>
      rcases List.mem_cons.mp member with h|h
      · subst w; exact ⟨fit,rfl⟩
      · exact x.property _ h
    next => exact x.property _ member⟩

def get16 (src : ByteArray) (x : Bounded src) (i : Nat) : UInt16 :=
  (readByte src x.val i).toUInt16 ||| ((readByte src x.val (i+1)).toUInt16 <<< 8)

def assignments (src : ByteArray) (e : ElfFile) (n : Nat) (g : Geometry) : Except String (Bounded src) :=
  layout (put src) (fun x => readByte src x.val) (get16 src) src e n g.off g.len g.ph g.sh g.phdrs (empty src) pure

end Patchelf.Elf.ResolutionCache.Phases
