import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

open Editor Header
open private mapped unique require from Editor.Dynamic

namespace ActiveTable

/-- Unbiased main-executable AT_PHDR when Linux encounters a file-backed table start. -/
def linux (ps : Array Entry) (off : Nat) : Option Nat :=
  (ps.toList.findRev? fun p =>
    p.kind == 1 && p.file.pos ≤ off && off < p.file.stop).map fun p =>
      p.va + (off - p.file.pos)

def firstCover (ps : Array Entry) (a : Area) : Option Entry :=
  (ps.toList.filter (·.kind == 1)).find? (fun p => p.file.covers a)

/-- The two candidate addresses used by the selected editor for the source table. -/
def claimed (ps : Array Entry) (base off : Nat) : Nat :=
  match ps.toList.filter (·.kind == 6) with | [p] => p.va | _ => base + off

private theorem unique_ok {xs : List α} {why : String} {a : α}
    (h : unique xs why = .ok a) : xs = [a] := by
  cases xs with
  | nil => contradiction
  | cons b t =>
    cases t with
    | nil => simpa [unique] using h
    | cons => contradiction

/-- The nominal runtime reader supplies one real, file-backed LOAD and its file origin. -/
private theorem origin (ps : Array Entry) (va len : Nat) (p : Entry) (off : Nat)
    (h : mapped ps ⟨va,len⟩ = .ok (p,off)) :
    p ∈ ps.toList ∧ p.kind = 1 ∧ p.va ≤ va ∧ va + len ≤ p.va + p.file.len ∧
      off = p.file.pos + (va-p.va) := by
  unfold mapped at h
  cases u : unique (ps.toList.filter fun p => p.kind == 1 &&
      (Area.mk va len).overlaps ⟨p.va,p.extent⟩) "missing or ambiguous runtime LOAD" with
  | error => simp [u,bind,Except.bind] at h
  | ok x =>
    simp only [u,bind,Except.bind] at h
    unfold require at h
    by_cases cover : ((Area.mk x.va x.file.len).covers ⟨va,len⟩ && decide (x.file.len ≤ x.extent)) = true
    · simp [cover,pure,Except.pure] at h
      obtain ⟨rfl,rfl⟩ := h
      have member : x ∈ ps.toList.filter (fun p => p.kind == 1 &&
          (Area.mk va len).overlaps ⟨p.va,p.extent⟩) := by rw [unique_ok u]; simp
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at member
      simp only [Area.covers,Area.stop,Bool.and_eq_true,decide_eq_true_eq] at cover
      exact ⟨member.1,member.2.1,cover.1.1,of_decide_eq_true cover.1.2,rfl⟩
    · simp [cover,throw] at h

private theorem select {rows : List α} {gate seen : α → Bool} {p : α}
    (one : rows.filter gate = [p]) (sub : ∀ x, seen x → gate x) (active : seen p) :
    rows.filter seen = [p] := by
  have eq : rows.filter seen = (rows.filter gate).filter seen := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : seen x = true <;> simp [h,sub x]
  rw [eq,one]
  simp [active]

/-- Nominal read success identifies both the Linux start owner and the candidate's full owner. -/
theorem agrees {ps : Array Entry} {a : Area} {va : Nat} {owner runtime : Entry}
    (len : 0 < a.len)
    (file : (ps.toList.filter (·.kind == 1)).filter (·.file.overlaps a) = [owner])
    (mem : mapped ps ⟨va,a.len⟩ = .ok (runtime,a.pos)) :
    linux ps a.pos = some va ∧ (firstCover ps a).map (fun p => p.va+(a.pos-p.file.pos)) = some va := by
  have ⟨member,load,le,covered,atFile⟩ := origin _ _ _ _ _ mem
  have full : runtime.file.covers a := by
    simp only [Area.covers,Area.stop,Bool.and_eq_true,decide_eq_true_eq]; simp_all <;> omega
  have subFull (p : Entry) (h : p.file.covers a) : p.file.overlaps a := by
    simp_all [Area.covers,Area.overlaps,Area.stop] <;> omega
  have memOwner : runtime ∈ (ps.toList.filter (·.kind == 1)).filter (·.file.overlaps a) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member,beq_iff_eq.mpr load⟩,subFull runtime full⟩
  rw [file,List.mem_singleton] at memOwner
  subst owner
  have allFull := select file subFull full
  let starts := fun p : Entry => p.kind == 1 && p.file.pos ≤ a.pos && a.pos < p.file.stop
  have subStart (p : Entry) (start : starts p) : p.file.overlaps a && p.kind == 1 := by
    simp_all [starts,Area.overlaps,Area.stop] <;> omega
  have active : starts runtime := by simp_all [starts,Area.covers,Area.stop] <;> omega
  rw [List.filter_filter] at file
  have one := select file subStart active
  unfold linux firstCover
  change ((ps.toList.findRev? starts).map _) = _ ∧ _
  rw [List.findRev?_eq_find?_reverse,← List.getLast?_filter,one,← List.head?_filter,allFull]
  simp only [List.getLast?_singleton,List.head?_cons,Option.map_some,Option.some.injEq,and_self]
  omega

/-- The actual original mapping gate, evaluated on one old file and virtual range. -/
def check (ps : Array Entry) (a : Area) (va : Nat) : Except String Unit := do
  let loads := ps.toList.filter (·.kind == 1)
  let owner ← unique (loads.filter (·.file.overlaps a)) "ambiguous file header or PHT"
  let (_,off) ← mapped ps ⟨va,a.len⟩
  require (owner.file.covers a && owner.info &&& 4 != 0 && off == a.pos &&
    pageSizes.all (fun q => !compatible ps q || filePagesWith ps q (fun flags => flags &&& 4 != 0) a.pos va a.len))
    "original mapped header and PHT disagree"

/-- Every success of this gate puts the table at Linux's elected address. -/
theorem checked {ps : Array Entry} {a : Area} {va : Nat}
    (h : check ps a va = .ok ()) : linux ps a.pos = some va ∧
      (firstCover ps a).map (fun p => p.va+(a.pos-p.file.pos)) = some va := by
  unfold check at h
  simp only [bind,Except.bind] at h
  split at h <;> first | contradiction | rename_i owner selected
  split at h <;> first | contradiction | rename_i pair found
  rcases pair with ⟨runtime,offset⟩
  unfold require at h
  split at h
  next guards =>
    have eq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guards).1).2
    have : offset = a.pos := eq_of_beq eq
    subst offset
    have inFile : owner ∈ (ps.toList.filter (·.kind == 1)).filter (·.file.overlaps a) := by
      rw [unique_ok selected]; simp
    have overlap := (List.mem_filter.mp inFile).2
    simp [Area.overlaps] at overlap
    have len := overlap.1.1.2
    exact agrees len (unique_ok selected) found
  next => contradiction

/-- The tested candidate changes only the branch without PT_PHDR. -/
def proposed (ps : Array Entry) (base : Nat) (a : Area) : Nat :=
  match ps.toList.filter (·.kind == 6) with
  | [p] => p.va
  | [] => (firstCover ps a).elim (base+a.pos) (fun p => p.va+(a.pos-p.file.pos))
  | _ => base+a.pos

theorem preserves {ps : Array Entry} {a : Area} {base : Nat}
    (h : check ps a (claimed ps base a.pos) = .ok ()) :
    proposed ps base a = claimed ps base a.pos := by
  have cover := (checked h).2
  unfold proposed claimed at *
  cases tags : ps.toList.filter (·.kind == 6) with
  | cons p tail => cases tail <;> rfl
  | nil =>
    rw [tags] at cover
    cases eq : firstCover ps a <;> simp_all

end ActiveTable
