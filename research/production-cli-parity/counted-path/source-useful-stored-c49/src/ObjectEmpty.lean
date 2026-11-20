import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView
namespace CountedStored.Objects

private theorem each (xs : List α) (step : α → β → Except String (ForInStep β)) (b : β)
    (h : ∀ x ∈ xs, step x b = .ok (.yield b)) : forIn xs b step = .ok b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.forIn_cons,h x List.mem_cons_self,bind,Except.bind] using
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))

def inactive (s : Slot → Nat) : Bool := s .info % 16 != 1 || s .fileSize == 0 || s .link == 0

theorem rows (v : View) (src : ByteArray) (sym : Nat → Slot → Nat)
    (h : ∀ j : Fin n, inactive (sym j) = true) :
    objectRows v src limit ro table n sym initial = .ok initial := by
  unfold objectRows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',bind_pure]
  apply each
  intro j hj
  have ok := h ⟨j,by simpa [Std.Legacy.Range.size] using hj⟩
  simp only [inactive] at ok
  simp [ok,pure,Except.pure]

def vacant (v : View) (src : ByteArray) (row : Section × Nat) : Prop :=
  let f := v.format
  (row.1.kind != 2 && row.1.kind != 11) = false →
    (row.1.file.within src.size && row.1.file.len%f.symbol.size == 0 &&
      f.field src f.sectionTable (v.shBase row.2) .entrySize == f.symbol.size) = true ∧
    ∀ j : Fin (row.1.file.len/f.symbol.size),
      inactive (f.field src f.symbol (row.1.file.pos+j*f.symbol.size)) = true

instance : Decidable (vacant v src row) := by unfold vacant; infer_instance

theorem linked (v : View) (src : ByteArray) (h : ∀ row ∈ v.sections.zipIdx.toList, vacant v src row) :
    objectLocationsWith v src limit ro = .ok [] := by
  unfold objectLocationsWith
  simp only [bind_pure,←Array.forIn_toList]
  apply each
  intro row mem
  by_cases skip : (row.1.kind != 2 && row.1.kind != 11) = true
  · simp [skip,pure,Except.pure]
  obtain ⟨good,empty⟩ := h row mem (Bool.eq_false_iff.mpr skip)
  simp [skip,good,rows v src (fun j => v.format.field src v.format.symbol (row.1.file.pos+j*v.format.symbol.size)) (limit:=limit) (ro:=ro) (table:=row.2) (initial:=[]) empty,need,bind,Except.bind,pure,Except.pure]

#print axioms linked
end CountedStored.Objects

namespace CountedStored.Objects
open Patchelf.Elf.ClassView.MappedPathSet

abbrev count (r : PathNameRole) := r.symbols.foldl (fun n names => max n names.size) 0
abbrev coords (r : PathNameRole) := dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols"
abbrev Key := List LoadPages × Except String Nat × Nat
abbrev key (r : PathNameRole) : Key := (r.layers,coords r,count r)

def noMapped (v : View) (src : ByteArray) (k : Key) : Prop :=
  k.2.2 = 0 ∨ ∃ addr bytes, k.2.1 = .ok addr ∧
    v.runtimeBytes (some k.1) src addr (k.2.2*v.format.symbol.size) = .ok bytes ∧
    ∀ j : Fin k.2.2, inactive (v.format.field bytes v.format.symbol (j*v.format.symbol.size)) = true

theorem mapped (s : PathNameSource) (r : PathNameRole) (h : noMapped s.view src (key r)) :
    runtimeObjects src s r = .ok [] := by
  rcases h with zero | ⟨addr,bytes,ha,hb,hj⟩
  · change count r = 0 at zero
    unfold count at zero
    simp [runtimeObjects,zero,pure,Except.pure]
  have only := rows s.view src (fun j => s.view.format.field bytes s.view.format.symbol (j*s.view.format.symbol.size))
    (limit:=256^s.view.format.word) (ro:=false) (table:=0) (initial:=[]) hj
  change coords r = .ok addr at ha
  change s.view.runtimeBytes (some r.layers) src addr (count r*s.view.format.symbol.size) = .ok bytes at hb
  simp [runtimeObjects,ha,hb,bind,Except.bind,only,pure,Except.pure]

#print axioms mapped
end CountedStored.Objects

namespace CountedStored.Objects
open Patchelf.Elf.ClassView.MappedPathSet

private theorem pureMap {xs : List α} (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem x hy)),
      bind,Except.bind,pure,Except.pure]

def emptyWorlds (s : PathNameSource) : List (Nat × List (List ObjectValue)) :=
  s.worlds.map fun w => (w.1,w.2.map (fun _ => []))

theorem observed (source : PathNameSource) (reading : pathNameSource src = .ok (some source))
    (sections : ∀ t ∈ source.view.sections.zipIdx.toList, vacant source.view src t)
    (roles : ∀ w ∈ source.worlds, ∀ r ∈ w.2, noMapped source.view src (key r)) :
    initialObjects src = .ok ([],emptyWorlds source) := by
  simp only [initialObjects,reading,bind,Except.bind,initialObjectsAt,linked _ _ sections,
    List.filter_nil,List.map_nil,List.forIn_nil,pure,Except.pure]
  let values (r : PathNameRole) := do
    let actual ← runtimeObjects src source r
    objectValues source.view src r.layers actual
  let world (w : Nat × List PathNameRole) : Except String _ := do
    return (w.1, ← w.2.mapM values)
  have all : source.worlds.mapM world = .ok (emptyWorlds source) := by
    apply pureMap
    intro w hw
    have every := @pureMap _ _ w.2 values (fun _ => []) (fun r hr => by
      simp [values,mapped _ _ (roles w hw r hr),objectValues,bind,Except.bind,pure,Except.pure])
    simp [world,every,bind,Except.bind,pure,Except.pure]
  change (source.worlds.mapM world >>= fun t => (Except.ok ([],t))) = _
  rw [all]; rfl

#print axioms observed
end CountedStored.Objects
