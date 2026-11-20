import Patchelf.Elf.MappedVersym
import Init.Data.Range.Lemmas

namespace Patchelf.Research.HashReach
open Patchelf.Elf ClassView MappedVersym

private theorem fold_heads (xs : List Nat) (initial : Nat) (value : Nat → Nat)
    (step : Nat → Nat → Except String (ForInStep Nat))
    (ok : ∀ i ∈ xs, ∀ n, step i n = .ok (.yield (max n (value i)))) :
    forIn xs initial step = .ok (xs.foldl (fun n i => max n (value i)) initial) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,ok x (by simp)]
    exact ih _ (fun i h => ok i (by simp [h]))

private theorem until_terminal {β : Type} (start len stop : Nat) (s t : β)
    (step : Nat → β → Except String (ForInStep β)) (inside : start ≤ stop ∧ stop < start+len)
    (advance : ∀ i, start ≤ i → i < stop → step i s = .ok (.yield s))
    (finish : step stop s = .ok (.done t)) :
    forIn (List.range' start len) s step = .ok t := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    rw [List.range'_succ,List.forIn_cons]
    by_cases here : start=stop
    · subst start; rw [finish]; rfl
    · rw [advance start (by omega) (by omega)]
      exact ih _ (by omega) (fun i lo => advance i (by omega))

private theorem fold_bound (xs : List Nat) (v : Nat → Nat) (s : Nat) :
    s ≤ xs.foldl (fun n i => max n (v i)) s ∧
    ∀ i ∈ xs, v i ≤ xs.foldl (fun n j => max n (v j)) s := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := ih (max s (v x))
    exact ⟨Nat.le_trans (Nat.le_max_left ..) h,fun i hi => by
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Nat.le_trans (Nat.le_max_right ..) h
      · exact hs i hi⟩

abbrev Reader := Nat → Nat → Except String ByteArray

/-- A slot is reached from a nonzero bucket by passing only nonterminal chain words. -/
def GNUReached (f : Format) (read : Reader) (chains first head ordinal : Nat) : Prop :=
  head ≠ 0 ∧ head ≤ ordinal ∧ ∀ i, head ≤ i → i < ordinal →
    ∃ word, read (chains+4*(i-first)) 4 = .ok word ∧ (f.read word 0 4).testBit 0 = false

theorem gnu_reaches (f : Format) (read : Reader) (addr limit : Nat)
    (header bloom heads : ByteArray) (stop : Nat)
    (hHeader : read addr 16 = .ok header)
    :
    let buckets := f.read header 0 4
    let first := f.read header 4 4
    let blooms := f.read header 8 4
    let start := addr+16+4*blooms
    let chains := start+4*buckets
    let head := fun i => f.read heads (4*i) 4
    let last := (List.range' 0 buckets).foldl (fun n i => max n (head i)) 0
    buckets ≠ 0 → (decide (blooms > 0) && (blooms &&& (blooms-1) == 0)) = true →
    read (addr+16) (4*blooms) = .ok bloom → bloom.data.all (· == 0) = false →
    read start (4*buckets) = .ok heads →
    (∀ i < buckets, head i = 0 ∨ first ≤ head i ∧ head i < limit) →
    last ≠ 0 → last ≤ stop ∧ stop < limit →
    (∀ i, last ≤ i → i < stop → ∃ w, read (chains+4*(i-first)) 4 = .ok w ∧
       (f.read w 0 4).testBit 0 = false) →
    (∃ w, read (chains+4*(stop-first)) 4 = .ok w ∧ (f.read w 0 4).testBit 0 = true) →
    gnuExportCount f read addr limit = .ok (stop+1) ∧
    ∀ i < buckets, ∀ k, GNUReached f read chains first (head i) k → k < stop+1 := by
  intro buckets first blooms start chains head last hBuckets hBloomSize hBloom live hHeads valid nonempty inside before endBit
  obtain ⟨word,hword,low⟩ := endBit
  constructor
  · simp only [gnuExportCount,hHeader,Bind.bind,Except.bind,Pure.pure,Except.pure]
    change (if (buckets == 0) = true then _ else _) = _
    simp only [beq_iff_eq,hBuckets,if_false]
    simp only [blooms] at hBloomSize hBloom
    simp only [ClassView.need,hBloomSize,ite_true,Pure.pure,Except.pure,hBloom,live,Bool.false_eq_true,ite_false]
    change (do let hs ← read start (4*buckets); _) = _
    rw [hHeads]
    simp only [Bind.bind,Except.bind]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    rw [fold_heads (List.range' 0 buckets) 0 head _]
    · change (if last = 0 then _ else _) = _
      rw [if_neg nonempty,Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size,Nat.add_sub_cancel,Nat.div_one]
      rw [until_terminal last (limit-last) stop _ ⟨some (stop+1),PUnit.unit⟩ _]
      · omega
      · intro i hi h
        obtain ⟨w,hw,hb⟩ := before i hi h
        simp only [chains,start,buckets,blooms,first] at hw
        simp only [hw,hb,Bool.false_eq_true,ite_false]
      · simp only [chains,start,buckets,blooms,first] at hword
        simp only [hword,low,ite_true]
    · intro i hi n
      have bound : i < buckets := by simpa using hi
      rcases valid i bound with hz|⟨lo,up⟩
      · have original := hz
        simp [head] at hz
        simp [hz,original]
      · simp [head,first] at lo up
        simp [lo,up,head]
  · intro i hi k hk
    by_cases small : k < stop+1
    · exact small
    exfalso
    have mem : i ∈ List.range' 0 buckets := by simpa using hi
    have le := (fold_bound (List.range' 0 buckets) head 0).2 i mem
    obtain ⟨other,found,otherBit⟩ := hk.2.2 stop (by change head i ≤ last at le; omega) (by omega)
    cases Except.ok.inj (hword.symm.trans found)
    simp [low] at otherBit
/-- Empty buckets and an all-zero Bloom filter each stop the actual reader before chains. -/
theorem zero_buckets {f : Format} {read : Reader} (hh : read addr 16 = .ok h) (zero : f.read h 0 4 = 0) :
    gnuExportCount f read addr limit = .ok 0 := by
  simp [gnuExportCount,hh,zero,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem zero_bloom {f : Format} {read : Reader} (hh : read addr 16 = .ok h)
    (shape : (decide (f.read h 8 4 > 0) && (f.read h 8 4 &&& (f.read h 8 4-1) == 0))=true)
    (hb : read (addr+16) (4*f.read h 8 4) = .ok b) (empty : b.data.all (· == 0)=true) :
    gnuExportCount f read addr limit = .ok 0 := by
  by_cases z : f.read h 0 4 = 0
  · exact zero_buckets hh z
  · simp only [gnuExportCount,hh,Bind.bind,Except.bind,Pure.pure,Except.pure,beq_iff_eq,z,if_false]
    simp only [ClassView.need,shape,ite_true,hb,empty,Pure.pure,Except.pure]

theorem zero_heads {f : Format} {read : Reader} (hh : read addr 16 = .ok h)
    (shape : (decide (f.read h 8 4 > 0) && (f.read h 8 4 &&& (f.read h 8 4-1) == 0))=true)
    (hb : read (addr+16) (4*f.read h 8 4) = .ok b)
    (hs : read (addr+16+4*f.read h 8 4) (4*f.read h 0 4) = .ok heads)
    (zero : ∀ i < f.read h 0 4, f.read heads (4*i) 4 = 0) :
    gnuExportCount f read addr limit = .ok 0 := by
  by_cases z : f.read h 0 4 = 0
  · exact zero_buckets hh z
  cases live : b.data.all (· == 0) with
  | true => exact zero_bloom hh shape hb live
  | false =>
    simp only [gnuExportCount,hh,Bind.bind,Except.bind,Pure.pure,Except.pure,beq_iff_eq,z,if_false]
    simp only [ClassView.need,shape,ite_true,hb,live,Bool.false_eq_true,if_false,hs,
      Pure.pure,Except.pure,Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    rw [fold_heads _ 0 (fun _ => 0) _]
    · have nochange (xs : List Nat) (n : Nat) : xs.foldl (fun a _ => max a 0) n = n := by
        induction xs generalizing n with
        | nil => rfl
        | cons _ _ ih => simpa using ih n
      rw [nochange]; rfl
    · intro i hi n; have bound : i < f.read h 0 4 := by simpa using hi
      simp [zero i bound]
end Patchelf.Research.HashReach
