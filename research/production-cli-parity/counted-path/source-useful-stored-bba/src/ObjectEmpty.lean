import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView
namespace CountedStored.Objects

private theorem each {m : Type → Type} [Monad m] [LawfulMonad m] (xs : List α) (step : α → β → m (ForInStep β)) (b : β)
    (h : ∀ x ∈ xs, step x b = pure (.yield b)) : forIn xs b step = pure b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.forIn_cons,h x List.mem_cons_self,pure_bind] using
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))

def inactive (s : Slot → Nat) : Bool := s .info % 16 != 1 || s .fileSize == 0 || s .link == 0

theorem rows (v : View) (src : ByteArray) (sym : Nat → Slot → Nat)
    (h : ∀ j : Fin n, inactive (sym j) = true) :
    objectRows v src limit ro table n sym initial skip = .ok initial := by
  unfold objectRows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',bind_pure]
  apply each
  intro j hj
  have ok := h ⟨j,by simpa [Std.Legacy.Range.size] using hj⟩
  simp only [inactive] at ok
  by_cases omitted : skip j = true <;> simp [ok,omitted,pure,Except.pure,bind,Except.bind]

def vacant (v : View) (src : ByteArray) (row : Section × Nat) : Prop :=
  let f := v.format
  (row.1.kind != 2 && row.1.kind != 11) = false →
    (row.1.file.within src.size && row.1.file.len%f.symbol.size == 0 &&
      f.field src f.sectionTable (v.shBase row.2) .entrySize == f.symbol.size) = true ∧
    ∀ j : Fin (row.1.file.len/f.symbol.size),
      inactive (f.field src f.symbol (row.1.file.pos+j*f.symbol.size)) = true

instance : Decidable (vacant v src row) := by unfold vacant; infer_instance

theorem linked (v : View) (src : ByteArray) (h : ∀ row ∈ v.sections.zipIdx.toList, vacant v src row) :
    objectLocationsWith v src limit ro skip = .ok [] := by
  unfold objectLocationsWith
  simp only [bind_pure,←Array.forIn_toList]
  apply each
  intro row mem
  by_cases ignored : (row.1.kind != 2 && row.1.kind != 11) = true
  · simp [ignored,pure,Except.pure]
  obtain ⟨good,empty⟩ := h row mem (Bool.eq_false_iff.mpr ignored)
  simp [ignored,good,rows v src (fun j => v.format.field src v.format.symbol (row.1.file.pos+j*v.format.symbol.size)) (limit:=limit) (ro:=ro) (table:=row.2) (initial:=[]) (skip:=skip row.2) empty,need,bind,Except.bind,pure,Except.pure]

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
  by_cases z : count r = 0
  · unfold count at z; simp [runtimeObjects,z,pure,Except.pure]
  change coords r = .ok addr at ha
  change s.view.runtimeBytes (some r.layers) src addr (count r*s.view.format.symbol.size) = .ok bytes at hb
  simp only [count] at z
  simp only [runtimeObjects,beq_iff_eq,z,↓reduceIte,ha,hb,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range']
  change (forIn _ [] _ >>= pure) = (Except.ok ([] : List ObjectLocation) : Except String _)
  rw [bind_pure]
  apply each
  intro j hj'
  have ok := hj ⟨j,by simpa [Std.Legacy.Range.size] using hj'⟩
  simp only [inactive] at ok
  simp [ok,pure,Except.pure]

#print axioms mapped
end CountedStored.Objects

namespace CountedStored.Objects
open Patchelf.Elf.ClassView.MappedPathSet

private theorem pureMap {xs : List α} (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  have hs := List.mapM_subtype (l:=xs.attach) (f:=fun x => pure (g x.val)) (g:=f)
    (fun x hx => (h x hx).symm)
  simpa using hs.symm


def early (f : Format) (src : ByteArray) (pos : Nat) : Bool :=
  let sym := f.field src f.symbol pos
  sym .info % 16 != 1 || sym .info / 16 != 0 || sym .flags % 4 != 2

def noMarker (v : View) (src : ByteArray) (row : Section × Nat) : Prop :=
  (row.1.kind == 2 || row.1.kind == 11) = true →
    ∀ j : Fin (row.1.file.len/v.format.symbol.size), early v.format src (row.1.file.pos+j*v.format.symbol.size) = true

instance : Decidable (noMarker v src row) := by
  unfold noMarker
  infer_instance

theorem markers (s : PathNameSource) (available : ∀ t ∈ s.view.sections.zipIdx.toList, noMarker s.view src t) :
    structuredObjects src s = [] := by
  simp only [structuredObjects,bind_pure,pure_bind,←Array.forIn_toList]
  apply each (m:=Id)
  intro t ht
  rcases t with ⟨tab,i⟩
  by_cases live : (tab.kind == 2 || tab.kind == 11) = true
  · simp only [live,↓reduceIte,Std.Legacy.Range.forIn_eq_forIn_range']
    congr 1
    apply each (m:=Id)
    intro j hj
    have test := available (tab,i) ht live ⟨j,by simpa [Std.Legacy.Range.size] using hj⟩
    have hit : s.view.sections[i]? = some tab := by simpa using (List.mk_mem_zipIdx_iff_getElem?.mp (by simpa using ht) : s.view.sections.toList[i]? = some tab)
    simp only [early] at test
    simp [structuredObject,hit,test,Id.run]
  · simp [live]

def emptyWorlds (s : PathNameSource) : List (Nat × List (List ObjectValue × List ObjectValue)) :=
  s.worlds.map fun w => (w.1,w.2.map (fun _ => ([],[])))

theorem observed (source : PathNameSource) (reading : pathNameSource src = .ok (some source))
    (sections : ∀ t ∈ source.view.sections.zipIdx.toList, vacant source.view src t)
    (skip : ∀ t ∈ source.view.sections.zipIdx.toList, noMarker source.view src t)
    (roles : ∀ w ∈ source.worlds, ∀ r ∈ w.2, noMapped source.view src (key r)) :
    initialObjects src = .ok ([],emptyWorlds source) := by
  simp only [initialObjects,reading,bind,Except.bind,initialObjectsAt,linked _ _ sections,markers source skip,List.append_nil,
    List.filter_nil,List.map_nil,List.forIn_nil,pure,Except.pure]
  let values (r : PathNameRole) := do
    let declared ← objectValues source.view src r.layers []
    let actual ← runtimeObjectValues src source r
    return (declared,actual)
  let world (w : Nat × List PathNameRole) : Except String _ := do
    return (w.1, ← w.2.mapM values)
  have all : source.worlds.mapM world = .ok (emptyWorlds source) := by
    apply pureMap
    intro w hw
    have every := @pureMap _ _ w.2 values (fun _ => ([],[])) (fun r hr => by
      simp [values,runtimeObjectValues,mapped _ _ (roles w hw r hr),objectValues,bind,Except.bind,pure,Except.pure])
    simp [world,every,bind,Except.bind,pure,Except.pure]
  change (source.worlds.mapM world >>= fun t => (Except.ok ([],t))) = _
  rw [all]; rfl

#print axioms observed
end CountedStored.Objects
