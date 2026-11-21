import TapeDefinitions
open Patchelf.Elf
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open StoredNeeded
def copied (f : Format) (src : ByteArray) (t : Span) (rs : Array (Nat × Nat)) (i : Nat) :
    Except String ByteArray :=
  let b := (cell f t i).bytes src
  if rs[i]!.1 == 0x70000035 then f.put b f.dynamic 0 .value ((rs[i]!.2+256^f.word-f.dynamic.size)%256^f.word) else .ok b

private theorem consLoop (run : Nat → Except String α) (addr : Nat → Span)
    (ids : List Nat) (acc out : List (Span × α))
    (h : forIn ids acc (fun i a => do return ForInStep.yield ((addr i,←run i)::a)) = .ok out) :
    (∀ x ∈ acc, x ∈ out) ∧ ∀ i ∈ ids, ∃ v, run i = .ok v ∧ (addr i,v) ∈ out := by
  induction ids generalizing acc with
  | nil => simp [pure,Except.pure] at h; subst out; simp
  | cons i is ih =>
    rw [List.forIn_cons] at h
    cases e : run i with
    | error m => simp [e,bind,Except.bind] at h
    | ok v =>
      simp only [e,pure,Except.pure,bind,Except.bind] at h
      obtain ⟨prior,tail⟩ := ih _ h
      exact ⟨fun x mem => prior _ (by simp [mem]), fun j mem => by
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨_,e,prior _ (by simp)⟩
        · exact tail j later⟩

theorem placeMembers (f : Format) (src : ByteArray) (t : Span) (rs : Array (Nat × Nat))
    (start out : Words) (h : f.placeRow src t rs none 21 0 start = .ok out) :
    f.checkSpare src t rs.size = .ok () ∧ (∃ x, f.stringWord src t.pos 21 0 = .ok x ∧ x ∈ out) ∧
    ∀ i < rs.size, ∃ b, copied f src t rs i = .ok b ∧ (cell f t (i+1),b) ∈ out := by
  let step := fun (i : Nat) (a : Words) => do
    return ForInStep.yield ((cell f t (i+1), ← copied f src t rs i)::a)
  have plan : f.placeRow src t rs none 21 0 start = (do
      f.checkSpare src t rs.size
      let words ← forIn [:rs.size] start step
      return (← f.stringWord src t.pos 21 0)::words) := by
    unfold Format.placeRow
    simp only [pure_bind,Nat.zero_mul,Nat.add_zero]
    congr 1
    funext u
    congr 1
    apply congrArg (forIn [:rs.size] start)
    funext i a
    simp only [step,copied,cell]
    split <;> simp [bind,Except.bind,pure,Except.pure]
  rw [plan] at h
  cases spare : f.checkSpare src t rs.size with
  | error m => simp [spare,bind,Except.bind] at h
  | ok u =>
    cases loop : forIn [:rs.size] start step with
    | error m => simp [spare,loop,bind,Except.bind] at h
    | ok words =>
      cases hd : f.stringWord src t.pos 21 0 with
      | error m => simp [spare,loop,hd,bind,Except.bind] at h
      | ok x =>
        simp [spare,loop,hd,bind,Except.bind,pure,Except.pure] at h
        subst out
        refine ⟨rfl,⟨x,rfl,by simp⟩,fun i hi => ?_⟩
        simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,
          Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range'] at loop
        obtain ⟨b,hb,member⟩ := (consLoop _ _ _ _ _ loop).2 i (List.mem_range.mpr hi)
        exact ⟨b,hb,List.mem_cons_of_mem _ member⟩
end Patchelf.Elf.ClassView.DebugCapacityProof
