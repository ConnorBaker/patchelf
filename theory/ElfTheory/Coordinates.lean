import Init.Data.List.Find
import Init.Data.Sum.Basic

namespace ElfTheory

/-- A reading selects a source coordinate or supplies a constant. -/
abbrev Probe (C : Type u) (V : Type v) := C ⊕ V

namespace Probe

def read (p : Probe C V) (file : C → V) : V := p.elim file id

/-- Substitute the interpretation of a coordinate into a reading. -/
def pull (k : C → Probe D V) (p : Probe C V) : Probe D V := p.elim k Sum.inr

@[simp] theorem read_pull (k : C → Probe D V) (p : Probe C V) (file : D → V) :
    read (pull k p) file = read p (fun c => read (k c) file) := by cases p <;> rfl

end Probe

namespace Coordinates

abbrev Request (C : Type u) (V : Type v) := List (Probe C V × V)

def Satisfies (ds : Request C V) (file : C → V) : Prop :=
  ∀ d ∈ ds, Probe.read d.1 file = d.2

def pull (k : C → Probe D V) (ds : Request C V) : Request D V :=
  ds.map fun (p,v) => (Probe.pull k p,v)

@[simp] theorem satisfies_pull_iff (k : C → Probe D V) (ds : Request C V) (file : D → V) :
    Satisfies (pull k ds) file ↔ Satisfies ds (fun c => Probe.read (k c) file) := by
  simp only [Satisfies,pull,List.forall_mem_map,Prod.forall,Probe.read_pull]

/-- Constant observations retain their value; requests sharing a reading agree. -/
def Consistent (ds : Request C V) : Prop :=
  (∀ d ∈ ds, d.1.isLeft ∨ d.1 = .inr d.2) ∧
  (∀ d ∈ ds, ∀ e ∈ ds, d.1 = e.1 → d.2 = e.2)

def update [DecidableEq C] (ds : Request C V) (old : C → V) (c : C) : V :=
  (ds.findSome? fun (p,v) => if p.getLeft? = some c then some v else none).getD (old c)

theorem consistent_of_satisfies (h : Satisfies ds file) : Consistent ds := by
  constructor
  · rintro ⟨p,v⟩ hv
    cases p with
    | inl => exact Or.inl rfl
    | inr k => exact Or.inr (congrArg Sum.inr (h _ hv))
  · intro d hd e he eq
    rw [← h d hd,← h e he,eq]

private theorem cell [DecidableEq C] (ds : Request C V) (old : C → V)
    (h : Consistent ds) (mem : (.inl c,v) ∈ ds) : update ds old c = v := by
  unfold update Option.getD
  split <;> rename_i found
  · obtain ⟨⟨p,x⟩,hx,eq⟩ := List.exists_of_findSome?_eq_some found
    cases p <;> simp_all [Sum.getLeft?]
    exact h.2 _ hx _ mem rfl
  · have := List.findSome?_eq_none_iff.mp found _ mem
    simp [Sum.getLeft?] at this

theorem satisfies_update_iff [DecidableEq C] (ds : Request C V) (old : C → V) :
    Satisfies ds (update ds old) ↔ Consistent ds := by
  refine ⟨consistent_of_satisfies,?_⟩
  rintro h ⟨p,v⟩ mem
  cases p with
  | inl c => exact cell ds old h mem
  | inr k => simpa [Probe.read,Sum.isLeft] using h.1 _ mem

theorem realizable_iff [DecidableEq C] (ds : Request C V) (old : C → V) :
    (∃ file, Satisfies ds file) ↔ Consistent ds :=
  ⟨fun ⟨_,h⟩ => consistent_of_satisfies h, fun h => ⟨_,(satisfies_update_iff ds old).2 h⟩⟩

theorem unchanged [DecidableEq C] (ds : Request C V) (old : C → V) (c : C)
    (away : ∀ v, (Sum.inl c,v) ∉ ds) : update ds old c = old c := by
  unfold update
  rw [List.findSome?_eq_none_iff.mpr]
  · rfl
  · rintro ⟨p,v⟩ mem
    cases p <;> simp_all [Sum.getLeft?]
    rintro rfl; exact away v mem

instance [DecidableEq C] [DecidableEq V] (ds : Request C V) : Decidable (Consistent ds) := by
  unfold Consistent; infer_instance

def solve? [DecidableEq C] [DecidableEq V] (ds : Request C V) (old : C → V) : Option (C → V) :=
  if Consistent ds then some (update ds old) else none

/-- The solver returns exactly the model satisfying the request and retaining every other coordinate. -/
theorem solve?_eq_some_iff [DecidableEq C] [DecidableEq V] (ds : Request C V) (old file : C → V) :
    solve? ds old = some file ↔ Satisfies ds file ∧ ∀ c, (∀ v, (Sum.inl c,v) ∉ ds) → file c = old c := by
  by_cases ok : Consistent ds
  · simp only [solve?,ok,ite_true,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨(satisfies_update_iff ds old).2 ok,unchanged ds old⟩
    · rintro ⟨sat,frame⟩
      funext c
      by_cases h : (Sum.inl c,file c) ∈ ds
      · exact cell ds old ok h
      · have away : ∀ v, (Sum.inl c,v) ∉ ds := by
          intro v hv; apply h
          rw [show file c = v from sat _ hv]; exact hv
        exact (unchanged ds old c away).trans (frame c away).symm
  · have bad : ¬ Satisfies ds file := fun h => ok (consistent_of_satisfies h)
    simp [solve?,ok,bad]

end Coordinates
end ElfTheory
