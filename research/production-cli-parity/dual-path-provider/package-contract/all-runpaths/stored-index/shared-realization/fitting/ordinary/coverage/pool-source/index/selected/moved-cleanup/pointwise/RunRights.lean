import Requested
open Patchelf Elf ClassView StoredNeeded I386Image MappedPathSet PoolSource
namespace Pointwise
def Proper (n : Nat) (ws : Words) := ∀ w ∈ ws, Good n w

private theorem scan_good (bs : ByteArray) (rs : List Span) (os : Moved.Occurrences) (seed : Words)
    (start : Proper bs.size seed) (bounds : ∀ o ∈ os, o.2.pos+o.1.size+1≤bs.size)
    (found : scan (SourceReads.actual bs) rs os seed=.ok ws) : Proper bs.size ws := by
  induction os generalizing seed with
  | nil => cases found; exact start
  | cons o tail ih =>
    obtain ⟨old,area⟩ := o
    let f := next (close (SourceReads.actual bs)) area.pos (eligible (SourceReads.actual bs) rs old area)
    let ls := List.range' 0 (old.size+1)
    let state := ls.foldl (fun s i => f i s) (⟨none,seed⟩ : State)
    let Inv := fun s : State => (∀ lo, s.fst=some lo → lo≤bs.size) ∧ Proper bs.size s.snd
    have good : Inv state := by
      apply List.foldlRecOn (motive := Inv) ls
      · exact ⟨by simp,start⟩
      · rintro ⟨opt,ws⟩ ⟨inside,good⟩ i hi
        have lim := bounds (old,area) (by simp)
        have h : area.pos+i≤bs.size := by
          simp only [ls,List.mem_range',Nat.one_mul,Nat.zero_add] at hi
          rcases hi with ⟨j,lt,rfl⟩;dsimp at lim;omega
        cases opt with
        | none => cases hm : eligible (SourceReads.actual bs) rs old area i <;>
            simp [Inv,f,next,hm,good,h]
        | some lo =>
          have left := inside lo rfl
          cases hm : eligible (SourceReads.actual bs) rs old area i <;>
            simp only [Inv,f,next,hm,ite_true,ite_false,Bool.false_eq_true,Option.getD_some]
          · refine ⟨by simp,?_⟩
            rintro w mem
            rcases List.mem_cons.mp mem with eq | tail
            · exact eq ▸ shape bs left h
            · exact good w tail
          · exact ⟨by simpa using inside,good⟩
    apply ih state.snd good.2 (fun o mem=>bounds o (by simp [mem]))
    simpa only [scan,List.forIn_cons,Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.sub_zero,
      Nat.add_sub_cancel,Nat.div_one] using found

private theorem inside_assigned {ws : Words} {w : Span × ByteArray} (well : Proper n ws)
    (mem : w ∈ ws) (i : Fin w.2.size) : assigned ws (w.1.pos+i.val)=some 88 := by
  induction ws with
  | nil => simp at mem
  | cons head tail ih =>
    have h := well head (by simp)
    let x := w.1.pos+i.val
    change assigned (head::tail) x=some 88
    by_cases fits : head.1.pos≤x ∧ x-head.1.pos<head.2.size
    · have code := h.2.2 ⟨x-head.1.pos,fits.2⟩
      simpa only [assigned,List.findSome?_cons,fits.1,
        ite_true,getElem?_pos head.2 (x-head.1.pos) fits.2] using congrArg some code
    · have missed : (if head.1.pos≤x then head.2[x-head.1.pos]? else none)=none := by
        split <;> first | rfl | (apply getElem?_neg;omega)
      have tailmem : w ∈ tail := by
        rcases List.mem_cons.mp mem with h | h
        · subst head; simp [x,i.isLt] at fits
        · exact h
      simp only [assigned,List.findSome?_cons,missed]
      exact ih (fun a ha=>well a (by simp [ha])) tailmem

theorem usable (bs : ByteArray) (os : Moved.Occurrences) (rs : List Span)
    (enrolled : ∀ o ∈ os, o.2.pos+o.1.size+1≤bs.size ∧
      ∀ i : Fin o.1.size, bs[o.2.pos+i.val]?=o.1[i.val]?)
    (fit : ∀ s ∈ rs, s.pos+s.len≤bs.size) :
    ∃ ws, scan (SourceReads.actual bs) rs os []=.ok ws ∧ Licensed bs ws rs ∧ emit bs ws=realize bs os rs := by
  obtain ⟨ws,run,seen⟩ := describes bs rs os [] (fun o mem=>(enrolled o mem).1)
  have good := scan_good bs rs os [] (by simp [Proper]) (fun o mem=>(enrolled o mem).1) run
  have meaning x : assigned ws x = if requested os rs x then some 88 else none := by
    rw [seen,overlap (SourceReads.actual bs) rs enrolled x];rfl
  refine ⟨ws,run,⟨?_,?_⟩,computes _ meaning⟩
  · intro w mem
    obtain ⟨length,sized,marked⟩ := good w mem
    exact ⟨length,sized,fun i=>by rw [marked i];exact inside_assigned good mem i⟩
  · intro span member
    refine ⟨fit span member,?_⟩
    intro w mem j lo hi
    have occupied : blocked rs (w.1.pos+j.val)=true :=
      List.any_eq_true.mpr ⟨_,member,by simp [lo,hi]⟩
    have hit := inside_assigned good mem j
    simp [meaning,requested,occupied] at hit
end Pointwise
