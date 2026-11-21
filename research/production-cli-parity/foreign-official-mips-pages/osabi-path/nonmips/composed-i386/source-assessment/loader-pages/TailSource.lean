import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView.PageComparison

private theorem allSteps (xs : List Nat) (f : Nat → Unit → Except String (ForInStep Unit))
    (each : ∀ i ∈ xs, f i () = .ok (.yield ())) : forIn xs () f = .ok () := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.forIn_cons, each i (by simp)]
    exact ih (fun k h => each k (by simp [h]))

def rounded (p : Slot → Nat) (g : Nat) : Span :=
  let lo := p .address/g*g
  ⟨lo,Layout.roundUp (p .address+p .memorySize) g-lo⟩

theorem tail (v : View) (src : ByteArray) (owner allocation g virt extra : Nat) (area : Span)
    (separate : ∀ i < v.segments.size, i ≠ owner →
      let p := v.format.field src v.format.program (v.phBase i)
      p .kind = 1 → area.overlaps (rounded p g) = false)
    (permissions : Layout.roundUp virt g = Layout.roundUp (virt+extra) g) :
    checkTailPages v src owner allocation area virt extra (some g) = .ok () := by
  unfold checkTailPages
  simp only [Option.getD_some,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,← List.range_eq_range']
  rw [allSteps]
  · simp [need,permissions]
  · intro i hi
    simp only [List.mem_range] at hi
    split
    · next h =>
      have ⟨hn,hk⟩ := Bool.and_eq_true_iff.mp h
      have ok := separate i hi (by simpa using hn) (by simpa using hk)
      simp only [rounded] at ok
      simp [need,ok]
      rfl
    · rfl

def qualifies (v : View) (src : ByteArray) (owner g virt extra : Nat) (area : Span) : Bool :=
  (decide (∀ i : Fin v.segments.size, i.val ≠ owner →
    let p := v.format.field src v.format.program (v.phBase i.val)
    p .kind = 1 → area.overlaps (rounded p g) = false)) &&
    (Layout.roundUp virt g == Layout.roundUp (virt+extra) g)

theorem admitted (v : View) (src : ByteArray) (owner allocation g virt extra : Nat) (area : Span)
    (ready : qualifies v src owner g virt extra area = true) :
    checkTailPages v src owner allocation area virt extra (some g) = .ok () := by
  obtain ⟨apart,bounds⟩ := Bool.and_eq_true_iff.mp ready
  exact tail _ _ _ _ _ _ _ _ (fun i hi => (of_decide_eq_true apart) ⟨i,hi⟩) (by simpa using bounds)
end Patchelf.Elf.ClassView.PageComparison
