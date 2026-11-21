import FastOrigin
import ZeroCells
open Patchelf.Elf.ClassView LoadedPrototype
namespace FastOrigin

private theorem traverse (indices : List Nat) (read : Nat → Except String UInt8) (acc : ByteArray) :
    forIn indices acc (fun i b => do return ForInStep.yield (b.push (← read i))) =
      (indices.mapM read).map (fun bs => ByteArray.mk (acc.data ++ bs.toArray)) := by
  induction indices generalizing acc with
  | nil => simp [Except.map,pure,Except.pure]
  | cons i rest ih =>
    cases r : read i with
    | error => simp [List.forIn_cons,List.mapM_cons,r,bind,Except.bind,pure,Except.pure,Except.map]
    | ok x =>
      have restEq := ih (acc.push x)
      cases t : rest.mapM read <;>
        simpa [List.forIn_cons,List.mapM_cons,r,t,bind,Except.bind,pure,Except.pure,
          Except.map,Functor.map,ByteArray.data_push] using restEq

theorem collectRange (n : Nat) (read : Nat → Except String UInt8) :
    collect n (fun i => read i) = ((List.range n).mapM read).map (fun bs => ByteArray.mk bs.toArray) := by
  unfold collect
  simp only [forIn'_eq_forIn,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.div_one,Nat.add_sub_cancel,pure_bind,bind_pure]
  rw [←List.range_eq_range',traverse]
  cases (List.range n).mapM read <;> simp [Except.map]
/-- Dense pointwise byte observation; a specification for comparison at any object size. -/
def observed (src : ByteArray) (ls : List LoadPages) (s : Span) :=
  ((List.range s.len).mapM (fun i => atByte src ls (s.pos+i))).map fun bs => ByteArray.mk bs.toArray

private theorem known {s : Span} {out : ByteArray} (len : out.size = s.len)
    (each : ∀ i : Fin s.len, atByte src ls (s.pos+i) = .ok (out[i.val]?.getD 0)) :
    observed src ls s = .ok out := by
  let val := fun i : Nat => out[i]?.getD 0
  have eq : (List.range s.len).map (fun i => atByte src ls (s.pos+i)) =
      (List.range s.len).map (fun i => (pure (val i) : Except String UInt8)) :=
    List.map_congr_left fun i hi => each ⟨i,List.mem_range.mp hi⟩
  have m := congrArg (fun (l : List (Except String UInt8)) => l.mapM id) eq
  have mapped : (List.range s.len).mapM (fun i => atByte src ls (s.pos+i)) =
      .ok ((List.range s.len).map val) := by simpa [Function.comp_def] using m
  simp only [observed,mapped,Except.map,Except.ok.injEq]
  apply ByteArray.ext
  apply Array.ext
  · simpa only [List.size_toArray,List.length_map,List.length_range] using len.symm
  · intro i hi _
    have bound : i < out.size := by simpa [len] using hi
    simpa [val,getElem?_pos out i bound] using (show out[i] = out.data[i] from rfl)

theorem runtimeSuccess (v : View) (h : v.runtimeBytes (some ls) src s.pos s.len = .ok out) :
    observed src ls s = .ok out := by
  rw [LoadedPrototype.same] at h
  cases orig : v.runtimeOrigin (some ls) src s.pos s.len with
  | error e =>
    simp only [LoadedPrototype.bytes,orig] at h
    by_cases lim : (s.pos+s.len ≤ 256^v.format.word ∧ s.len ≤ src.size)
    · simp [lim,need,bind,Except.bind,pure,Except.pure] at h
      unfold observed
      rw [←collectRange]
      exact h
    · simp [need,lim,bind,Except.bind] at h
  | ok area =>
    cases e : pageOrigin ls s with
    | none => simp [View.runtimeOrigin,e,bind,Except.bind] at orig
    | some off =>
      by_cases b : off+s.len ≤ src.size
      · have eq := direct v e b
        rw [←LoadedPrototype.same] at h
        rw [eq.1] at h
        cases h
        exact known (by simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left b]) eq.2
      · simp [View.runtimeOrigin,e,b,need,bind,Except.bind] at orig

/-- The existing payload representation, interpreted by reading every address in ordinal order. -/
def meaning (src : ByteArray) (ls : List LoadPages) (s : Span) :=
  (observed src ls s).map fun bytes => (s.len,if bytes.data.all (· == 0) then none else some bytes)

private theorem zeroMeaning {s : Span} (all : ∀ i < s.len, initialByte ls (s.pos+i) = .zero) :
    meaning src ls s = .ok (s.len,none) := by
  let z : ByteArray := ⟨Array.replicate s.len 0⟩
  have len : z.size = s.len := by simp [z,ByteArray.size]
  have xs := known (ls := ls) (src := src) len (fun i => by
    simp [atByte,initialOffset,all i i.isLt,getElem?_pos z i.val (by simp [len]),
      z,ByteArray.getElem_eq_getElem_data,bind,Except.bind,pure,Except.pure])
  have allZero : z.data.all (· == 0) = true := Array.all_eq_true_iff_forall_mem.mpr (by simp [z])
  simp only [meaning,xs,Except.map,allZero,if_true]

/-- Any success of the existing reader has exactly the pointwise initial bytes. -/
theorem payloadSuccess (old : objectPayload v src ls s = .ok result) :
    meaning src ls s = .ok result := by
  have material (read : (do
      let bytes ← v.runtimeBytes (some ls) src s.pos s.len
      pure (s.len,if bytes.data.all (· == 0) then none else some bytes)) = .ok result) :
      meaning src ls s = .ok result := by
    cases r : v.runtimeBytes (some ls) src s.pos s.len with
    | error => simp [r,bind,Except.bind] at read
    | ok b => simpa [meaning,runtimeSuccess v r,Except.map] using (show Except.ok
        (s.len,if b.data.all (· == 0) then none else some b) = Except.ok (ε := String) result by
          simpa [r,bind,Except.bind,pure,Except.pure] using read)
  rw [ZeroCells.changedOnly] at old
  split at old
  · rename_i gate
    simp only [Bool.and_eq_true] at gate
    cases old
    exact zeroMeaning fun i hi => (ZeroCells.uniform_iff ls s).mp gate.2 _ (by omega) (by omega)
  · unfold Baseline.objectPayload at old
    split at old
    · rename_i layer last
      split at old
      · rename_i cov
        cases old
        exact zeroMeaning fun _ i => covering last cov i
      · exact material old
    · exact material old

def compact {n : Nat} (f : Fin n → UInt8) : Nat × Option ByteArray :=
  let a := Array.ofFn f
  (n,if a.all (· == 0) then none else some ⟨a⟩)

theorem agrees (old : objectPayload v src ls s = .ok result) (f : Fin s.len → UInt8)
    (each : ∀ i : Fin s.len, atByte src ls (s.pos+i) = .ok (f i)) : result = compact f := by
  let bs : ByteArray := ⟨Array.ofFn f⟩
  have len : bs.size = s.len := by simp [bs,ByteArray.size]
  have h := known (src := src) (ls := ls) len fun i => by
    rw [each i]
    simp [getElem?_pos bs i.val (by simp [len]),bs,ByteArray.getElem_eq_getElem_data]
  have bytes := payloadSuccess old
  simpa only [meaning,h,Except.map,Except.ok.injEq] using bytes.symm
end FastOrigin
