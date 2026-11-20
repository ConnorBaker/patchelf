import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView

namespace SegmentReview

def good : ByteArray := ⟨#[6,0,0,0,2,0,0,0,182,108,168,99,78,105,120,79,83,0,0,0,0,0,0,0]⟩
def bad : ByteArray := ⟨#[255,255,255,255,0,0,0,0,182,108,168,99]⟩
def records (shared : Bool) (bs : ByteArray) : Except String (List Nat) := do
  return (← cacheNotesIn ⟨true,false⟩ ⟨3,⟨100,bs.size⟩,4,shared⟩ bs).map (·.record.pos)

#guard (records true (good ++ bad ++ good)).toOption == some [100]
#guard (records true (bad ++ good)).toOption == some []
#guard (records true (good ++ good ++ bad)).toOption == some [100,124]
#guard (records false (good ++ bad)).toOption == none
#guard (records false (bad ++ good)).toOption == some []

/-- A bounded segment cursor keeps all previously elected records when the
    next header is truncated or claims an out-of-bounds name or descriptor. -/
theorem stop_preserves_prefix (f : Format) (bs : ByteArray) (select : Nat → Span → Span → Span → Option α)
    (align : Nat → Nat) (pos : Nat) (acc : List α) (fuel : Nat)
    (bad : bs.size < pos+12 ∨ bs.size < pos+12+f.read bs pos 4 ∨
      bs.size < pos+align (12+f.read bs pos 4)+f.read bs (pos+4) 4) :
    recordsIn.walk f bs select align pos acc fuel = .ok acc.reverse := by
  cases fuel with
  | zero => rfl
  | succ _ =>
    rcases bad with h | h | h <;> simp [recordsIn.walk, h] <;> rfl

#print axioms stop_preserves_prefix
end SegmentReview
