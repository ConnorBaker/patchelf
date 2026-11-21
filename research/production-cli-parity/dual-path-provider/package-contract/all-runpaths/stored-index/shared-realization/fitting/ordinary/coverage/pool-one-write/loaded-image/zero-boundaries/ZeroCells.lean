import Baseline
open Patchelf.Elf.ClassView
namespace ZeroCells

def edges (p : LoadPages) :=
  [p.fileVA.pos,p.fileVA.pos+p.fileVA.len,p.zeroVA.pos,p.zeroVA.pos+p.zeroVA.len]

def zero : InitialByte → Bool
  | .zero => true
  | _ => false

private theorem sameHit (s : Span) (lo : s.pos ≤ x ↔ s.pos ≤ y)
    (hi : s.pos+s.len ≤ x ↔ s.pos+s.len ≤ y) :
    s.overlaps ⟨x,1⟩ = s.overlaps ⟨y,1⟩ := by
  simp [Span.overlaps, Nat.lt_succ_iff,lo,show x < s.pos+s.len ↔ y < s.pos+s.len by omega]

private theorem sameCell (ls : List LoadPages)
    (same : ∀ e ∈ ls.flatMap edges, e ≤ x ↔ e ≤ y) :
    zero (initialByte ls x) = zero (initialByte ls y) := by
  unfold initialByte
  apply List.foldl_rel (r := fun a b => zero a = zero b) rfl
  intro l hl a b ab
  have ends (n) (mem : n ∈ edges l) := same n (List.mem_flatMap.mpr ⟨l,hl,mem⟩)
  have file := sameHit l.fileVA (ends _ (by simp [edges])) (ends _ (by simp [edges]))
  have fill := sameHit l.zeroVA (ends _ (by simp [edges])) (ends _ (by simp [edges]))
  rw [file,fill]
  split <;> (first | rfl | split <;> (first | assumption | split <;> rfl))

private theorem classifies (ls : List LoadPages) (s : Span) :
    zeroFillCovers ls s = true ↔ ∀ x, s.pos ≤ x → x < s.pos+s.len → zero (initialByte ls x) = true := by
  change (s.pos :: ls.flatMap edges).all (fun x => !(s.pos ≤ x && x < s.pos+s.len) || zero (initialByte ls x)) = true ↔ _
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro sampled x lo hi
    let all := s.pos :: ls.flatMap edges
    let prior := all.filter (· ≤ x)
    have start : s.pos ∈ prior := by simp [prior,all,lo]
    let m := prior.max (List.ne_nil_of_mem start)
    have atMax : m ∈ prior := List.max_mem _
    have cut := List.mem_filter.mp atMax
    have lower : s.pos ≤ m := List.le_max_of_mem start
    have upper : m ≤ x := of_decide_eq_true cut.2
    have hcell : zero (initialByte ls m) = zero (initialByte ls x) := by
      apply sameCell
      intro e he
      constructor
      · exact (Nat.le_trans · upper)
      · intro ex
        apply List.le_max_of_mem (l := prior)
        simp [prior,all,he,ex]
    rw [←hcell]
    exact (sampled _ cut.1).resolve_left (by omega)
  · intro all x _; by_cases l : s.pos ≤ x <;> by_cases u : x < s.pos+s.len <;> simp_all

theorem uniform_iff (ls : List LoadPages) (s : Span) :
    zeroFillCovers ls s = true ↔ ∀ x, s.pos ≤ x → x < s.pos+s.len → initialByte ls x = .zero := by
  have eq (b : InitialByte) : zero b = true ↔ b = .zero := by cases b <;> simp [zero]
  simpa only [eq] using classifies ls s

theorem ext {s : Span} (h : ∀ x, s.pos ≤ x → x < s.pos+s.len →
      initialByte left x = initialByte right x) : zeroFillCovers left s = zeroFillCovers right s := by
  apply Bool.eq_iff_iff.mpr
  simp only [uniform_iff]
  constructor <;> intro all x lo hi
  · rw [←h x lo hi]; exact all x lo hi
  · rw [h x lo hi]; exact all x lo hi

/-- The successful certificate computes zero using the actual byte-origin/effective-file reader. -/
theorem offsetZero (h : zeroFillCovers ls s = true) (lo : s.pos ≤ x) (hi : x < s.pos+s.len) :
    initialOffset ls fileSize x = .ok none := by
  simp [initialOffset,(uniform_iff ls s).mp h x lo hi,pure,Except.pure]

private theorem tooLarge {v : View} {s : Span} {ls : List LoadPages} {src : ByteArray} (large : src.size < s.len) :
    v.runtimeBytes (some ls) src s.pos s.len = .error "unsupported i386 runtime extent" := by
  cases h : pageOrigin ls s with
  | none => simp [View.runtimeBytes,View.runtimeOrigin,h,need,show ¬s.len ≤ src.size by omega,bind,Except.bind]
  | some off => simp [View.runtimeBytes,View.runtimeOrigin,h,need,show ¬s.len ≤ src.size by omega,
      show ¬off+s.len ≤ src.size by omega,bind,Except.bind]

/-- An exact old/new equation. Only a bounded oversized zero-fill certificate can change a result. -/
theorem changedOnly (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    objectPayload v src ls s =
      (if src.size < s.len && s.pos+s.len ≤ 256^v.format.word && zeroFillCovers ls s
       then .ok (s.len,none) else Baseline.objectPayload v src ls s) := by
  cases h : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) <;>
    simp only [objectPayload,Baseline.objectPayload,h,bind,Except.bind,pure,Except.pure] <;>
    repeat' first | split | rfl | contradiction

theorem keepsSuccess (old : Baseline.objectPayload v src ls s = .ok value) :
    objectPayload v src ls s = .ok value := by
  rw [changedOnly]
  split
  · rename_i can
    simp only [Bool.and_eq_true,decide_eq_true_eq] at can
    unfold Baseline.objectPayload at old
    rw [tooLarge can.1.1] at old
    split at old
    · split at old <;> first | exact old | contradiction
    · contradiction
  · exact old

#print axioms classifies
#print axioms sameHit
#print axioms sameCell
#print axioms tooLarge
#print axioms uniform_iff
#print axioms ext
#print axioms offsetZero
#print axioms changedOnly
#print axioms keepsSuccess
end ZeroCells
