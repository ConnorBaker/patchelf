import ElfTheory.Coordinates

namespace ElfTheory.Dependent
open Coordinates

abbrev Alternatives (C : Type u) (V : Type v) := List (Request C V)

def Models (qs : Alternatives C V) (file : C → V) : Prop :=
  ∃ q ∈ qs, Satisfies q file

/-- An inverse image of each successful reading in finite coordinate constraints. -/
structure Inverse (r : (C → V) → Option A) where
  compile : A → Alternatives C V
  exact_iff : ∀ file a, Models (compile a) file ↔ r file = some a

/-- Conjunction of disjunctive coordinate requirements distributes over each choice. -/
def both (xs ys : Alternatives C V) : Alternatives C V :=
  xs.flatMap fun x => ys.map (x ++ ·)

@[simp] theorem models_both : Models (both xs ys) file ↔ Models xs file ∧ Models ys file := by
  simp only [Models,both,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,h⟩
    exact ⟨⟨x,hx,fun d hd => h d (List.mem_append_left _ hd)⟩,
           ⟨y,hy,fun d hd => h d (List.mem_append_right _ hd)⟩⟩
  · rintro ⟨⟨x,hx,sx⟩,⟨y,hy,sy⟩⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,fun d hd => (List.mem_append.mp hd).elim (sx d) (sy d)⟩

def Inverse.probe (p : Probe C V) : Inverse (fun file => some (p.read file)) where
  compile v := [[(p,v)]]
  exact_iff file v := by simp [Models,Satisfies]

/-- An observation independent of the editable coordinates imposes either no constraints or an impossibility. -/
def Inverse.fixed [DecidableEq A] (v : Option A) : Inverse (fun _ : C → V => v) where
  compile a := if v = some a then [[]] else []
  exact_iff file a := by by_cases h : v = some a <;> simp [h,Models,Satisfies]

/-- Both readings are evaluated on the same candidate file, including the selector. -/
def Inverse.bind {r : (C → V) → Option A} {k : A → (C → V) → Option B}
    (ir : Inverse r) (ik : ∀ a, Inverse (k a)) (choices : List A)
    (covers : ∀ file a b, r file = some a → k a file = some b → a ∈ choices) :
    Inverse (fun file => (r file).bind fun a => k a file) where
  compile b := choices.flatMap fun a => both (ir.compile a) ((ik a).compile b)
  exact_iff file b := by
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨q,hq,sq⟩
      obtain ⟨a,_,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨ha,hb⟩ := models_both.mp ⟨q,hq,sq⟩
      exact ⟨a,(ir.exact_iff ..).mp ha,((ik a).exact_iff ..).mp hb⟩
    · rintro ⟨a,ha,hb⟩
      obtain ⟨q,hq,sq⟩ := models_both.mpr ⟨(ir.exact_iff ..).mpr ha,((ik a).exact_iff ..).mpr hb⟩
      exact ⟨q,List.mem_flatMap.mpr ⟨a,covers file a b ha hb,hq⟩,sq⟩

def solve? [DecidableEq C] [DecidableEq V] (qs : Alternatives C V) (old : C → V) :=
  qs.findSome? (Coordinates.solve? · old)

theorem solve?_sound [DecidableEq C] [DecidableEq V] (qs : Alternatives C V) (old file : C → V)
    (h : solve? qs old = some file) : Models qs file := by
  obtain ⟨q,mem,s⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨q,mem,((Coordinates.solve?_eq_some_iff ..).mp s).1⟩

theorem solve?_eq_none_iff [DecidableEq C] [DecidableEq V] (qs : Alternatives C V) (old : C → V) :
    solve? qs old = none ↔ ¬ ∃ file, Models qs file := by
  rw [solve?,List.findSome?_eq_none_iff]
  constructor
  · rintro h ⟨file,q,mem,sat⟩
    simpa [Coordinates.solve?,consistent_of_satisfies sat] using h q mem
  · intro h q mem
    have no : ¬ Consistent q := fun c => h ⟨_,q,mem,(satisfies_update_iff q old).mpr c⟩
    simp [Coordinates.solve?,no]

theorem Inverse.unsolvable_iff [DecidableEq C] [DecidableEq V] {r : (C → V) → Option A}
    (ir : Inverse r) (old : C → V) (a : A) :
    solve? (ir.compile a) old = none ↔ ¬ ∃ file, r file = some a := by
  simp only [solve?_eq_none_iff,ir.exact_iff]

private def selectedBit : Inverse (fun f : Fin 3 → Bool => (some (f 0)).bind
    fun b => some (f (if b then 2 else 1))) :=
  (Inverse.probe (.inl 0)).bind (fun b => Inverse.probe (.inl (if b then 2 else 1)))
    [false,true] (by rintro f b _ _ _; cases b <;> simp)

-- Retain the original false at coordinate 1 while making the selected bit true.
-- The only feasible selector moves from false to true and reads coordinate 2.
example : (solve? (both (selectedBit.compile true) [[(.inl 1,false)]]) (fun _ => false)).map
    (fun f => [f 0,f 1,f 2]) = some [true,false,true] := rfl

-- Aliases of the newly elected coordinate and its selector can rule out both alternatives.
example : (solve? (both (selectedBit.compile true) [[(.inl 0,false),(.inl 1,false)]])
    (fun _ => false)).isNone := rfl

end ElfTheory.Dependent
