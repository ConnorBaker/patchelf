import Editor.Header
import Std.Data.Iterators.Lemmas.Producers.Range
import Init.Data.Iterators.Lemmas.Consumers.Loop

namespace ElfTheory.ExistingBytes
open Editor.Header Std

/-- A forbidden interval splits the remaining starts into two ordered alternatives.
    Empty gaps stop before any file byte is read. -/
private def gaps (visit : Nat → Nat → Option α) (len : Nat) : List Area → Nat → Nat → Option α
  | [], lo, hi => if lo+len ≤ hi then visit lo hi else none
  | a :: rest, lo, hi =>
    if lo+len > hi then none
    else if a.len == 0 || a.stop ≤ lo || hi ≤ a.pos then gaps visit len rest lo hi
    else gaps visit len rest lo (min hi a.pos) <|> gaps visit len rest (max lo a.stop) hi

/-- Try the leftmost complete placement. Hard intervals forbid storage; a subscribed
    byte can overlap when its original value agrees. A refused continuation resumes
    at the next aligned start. Only overlapping subscriptions require file reads. -/
def find? (src payload : ByteArray) (window : Area) (align : Nat) (occupied held : List Area)
    (trial : Nat → Option α) : Option α :=
  let k := max align 1
  gaps (fun lo hi =>
    (lo/k...((hi-payload.size)/k+1)).iter.findSome? fun i =>
      let pos := i*k
      if lo ≤ pos && preserves src held [(pos,payload)] then trial pos else none) payload.size occupied window.pos (min window.stop src.size)

private theorem gaps_of {visit : Nat → Nat → Option α} {occupied : List Area}
    (positive : 0 < len) (inside : lo ≤ pos ∧ pos + len ≤ hi)
    (free : ∀ a ∈ occupied, a.overlaps ⟨pos,len⟩ = false)
    (accept : ∀ l h, l ≤ pos → pos + len ≤ h → (visit l h).isSome) :
    (gaps visit len occupied lo hi).isSome := by
  induction occupied generalizing lo hi with
  | nil => simpa [gaps,show lo+len ≤ hi by omega] using accept lo hi inside.1 inside.2
  | cons a rest ih =>
    have tail := fun b (h : b ∈ rest) => free b (.tail _ h)
    simp only [gaps,show ¬ lo+len > hi by omega,ite_false]
    split
    · exact ih inside tail
    · rename_i overlaps
      have apart := free a (.head _)
      simp [Area.overlaps,Area.stop,positive] at apart overlaps
      by_cases left : pos+len ≤ a.pos
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (ih (hi := min hi a.pos) ⟨inside.1,Nat.le_min.mpr ⟨inside.2,left⟩⟩ tail)
        simp [hx]
      · have right : a.stop ≤ pos := by
          have := apart (by omega) (decide_eq_true (by omega))
          exact Nat.le_of_not_gt (of_decide_eq_false this)
        cases h : gaps visit len rest lo (min hi a.pos) with
        | some => rfl
        | none => exact ih ⟨Nat.max_le.mpr ⟨inside.1,right⟩,inside.2⟩ tail

theorem find_of {src payload : ByteArray} {window : Area} {trial : Nat → Option α}
    (positive : 0 < payload.size) (inside : window.pos ≤ pos ∧ pos + payload.size ≤ min window.stop src.size)
    (aligned : pos % max align 1 = 0) (free : ∀ a ∈ occupied, a.overlaps ⟨pos,payload.size⟩ = false)
    (kept : preserves src held [(pos,payload)] = true) (admitted : (trial pos).isSome) :
    (find? src payload window align occupied held trial).isSome := by
  apply gaps_of positive inside free
  intro l h low high
  have eq := Nat.div_add_mod pos (max align 1)
  have restored : pos / max align 1 * max align 1 = pos := by rw [Nat.mul_comm]; omega
  rw [← Iter.findSome?_toList,Rco.toList_iter,List.findSome?_isSome_iff]
  refine ⟨pos/max align 1,Rco.mem_toList_iff_mem.mpr ⟨Nat.div_le_div_right low,?_⟩,?_⟩
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (show pos ≤ h-payload.size by omega))
  · simpa [restored,low,kept] using admitted

end ElfTheory.ExistingBytes
