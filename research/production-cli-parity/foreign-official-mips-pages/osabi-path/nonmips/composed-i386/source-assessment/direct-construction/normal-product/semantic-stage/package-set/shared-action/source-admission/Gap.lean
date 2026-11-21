import Patchelf.Elf.SourceInsertion.Preparation
open Patchelf Elf ClassView PoolAppend
namespace PathlessAdmission

private theorem allSteps (xs : List Nat) (f : Nat → Unit → Except String (ForInStep Unit))
    (each : ∀ i∈xs, f i () = .ok (.yield ())) : forIn xs () f = .ok () := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.forIn_cons,each i (by simp)]
    exact ih (fun k h => each k (by simp [h]))

/-- Each other LOAD uses the allocation page and the larger declared alignment. -/
theorem tail (v : View) (src : ByteArray) (owner page virt extra : Nat)
    (apart : ∀ i<v.segments.size, i≠owner →
      let p := v.format.field src v.format.program (v.phBase i)
      let o := v.format.field src v.format.program (v.phBase owner)
      p .kind=1 → ∀g∈[page,max page (max (o .alignment) (p .alignment))],
      let lo := p .address/g*g
      (Span.mk virt extra).overlaps ⟨lo,Layout.roundUp (p .address+p .memorySize) g-lo⟩=false)
    (endPage : Layout.roundUp virt page=Layout.roundUp (virt+extra) page) :
    checkTailPages v src owner page ⟨virt,extra⟩ virt extra=.ok () := by
  unfold checkTailPages
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range']
  rw [allSteps]
  · simp [need,endPage,pure,Except.pure,bind,Except.bind]
  · intro i hi
    simp only [List.mem_range] at hi
    split
    · next cond =>
      obtain ⟨hn,hk⟩ := Bool.and_eq_true_iff.mp cond
      have congruent := apart i hi (by simpa using hn) (by simpa using hk)
      simp only at congruent
      rw [allSteps]
      · rfl
      · intro g hg
        simp [need,congruent g hg,pure,Except.pure,bind,Except.bind]
    · rfl

/-- The genuine ELF's original numeric fields suffice for every raw request
    of at most 2685 bytes, irrespective of its contents. -/
theorem originalGap (o : Source src text)
    (virt : o.virtualEnd=134513976) (cut : o.cut=1336)
    (aligned : o.v.format.field src o.v.format.sectionTable (o.v.shBase o.ds) .alignment=1)
    (pool : o.pool.file.pos+o.pool.file.len≤src.size) (len : o.pool.file.len=74)
    (pa : o.v.format.field src o.v.format.program (o.v.phBase o.load) .alignment=4096)
    (others : ∀ i<o.v.segments.size, i≠o.load →
      let p := o.v.format.field src o.v.format.program (o.v.phBase i)
      p .kind=1 → p .address=134518072 ∧ p .memorySize=292 ∧ p .alignment=4096)
    (bound : text.size≤2685) :
    checkTailPages o.v src o.load 4096 ⟨o.virtualEnd,o.area.len⟩ o.virtualEnd o.area.len=.ok () := by
  have plen : (o.pool.file.bytes src).size=74 := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left pool]; omega
  have size : o.area.len=74+text.size+1 := by
    simp [Source.area,Source.move,aligned,cut,Layout.roundUp,plen,ByteArray.size_push]
    omega
  apply tail
  · intro i hi ne; dsimp only; intro hk g hg
    obtain ⟨addr,mem,align⟩ := others i hi ne hk
    simp only [pa,align,Nat.max_self,List.mem_cons,List.not_mem_nil,or_false,or_self] at hg
    subst g
    simp [Span.overlaps,Layout.roundUp,addr,mem,virt,size] <;> omega
  · rw [virt,size]
    simp [Layout.roundUp]; omega
end PathlessAdmission
#print axioms PathlessAdmission.originalGap
