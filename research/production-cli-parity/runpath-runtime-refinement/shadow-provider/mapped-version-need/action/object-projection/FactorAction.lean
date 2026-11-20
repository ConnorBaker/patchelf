import Patchelf.Elf.MappedRequirements
open Patchelf.Elf
namespace Patchelf.Elf.VersionReference
open StoredNeeded

def mapRequest (f : ByteArray → ByteArray) (r : Request) : Request := {r with provider := f r.provider}

theorem lookup_map_values [BEq α] (xs : List (α × β)) (f : β → γ) (k : α) :
    (xs.map (fun x => (x.1,f x.2))).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨key,val⟩ := x
    by_cases h : k == key <;> simp [List.lookup_cons,h,ih]

theorem slots_action (rs : List Requirement) (p : List Names) :
    slots rs p = (slots rs []).map (fun x => (x.1,mapRequest (rename p) x.2)) := by
  simp [slots,List.map_flatMap,List.map_map,Function.comp_def,mapRequest,rename]

theorem request_action (rs : List Requirement) (p : List Names) (raw : Nat) :
    request rs p raw = (request rs [] raw).map (mapRequest (rename p)) := by
  rw [request,slots_action rs p, ← List.map_reverse,lookup_map_values]
  rfl

def mapBinding (f : ByteArray → ByteArray) : Binding → Binding
  | .imported r => .imported (mapRequest f r)
  | .exact raw selected => .exact raw (selected.map (mapRequest f))

theorem binding_action (f : ClassView.Format) (rs : List Requirement) (p : List Names)
    (sym : ByteArray) (i raw : Nat) (allow : Bool) :
    binding f rs p sym i raw allow = mapBinding (rename p) (binding f rs [] sym i raw allow) := by
  unfold binding selectedBinding
  rw [request_action rs p]
  cases h : request rs [] raw with
  | none => rfl
  | some r =>
    simp only [Option.map_some,mapRequest]
    split <;> rfl

theorem bindings_action (f : ClassView.Format) (rs : List Requirement) (p : List Names)
    (allow : Bool) (t : MappedVersym.Table) :
    bindings f rs p allow t = (bindings f rs [] allow t).map (mapBinding (rename p)) := by
  change (List.range _).map (fun i => binding f rs p t.symbols i _ allow) =
    ((List.range _).map (fun i => binding f rs [] t.symbols i _ allow)).map _
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  exact binding_action _ _ _ _ _ _ _

end Patchelf.Elf.VersionReference

namespace Patchelf.Elf.MappedRequirements
open StoredNeeded
abbrev Body :=
  List (Array (Nat × ByteArray)) ×
  List (List (ByteArray × Nat × List Auxiliary)) ×
  List (List ((Nat × Nat × Nat × Nat) × ByteArray)) ×
  List (MappedVersym.Lookup × ByteArray × Array (Option ByteArray) × Array (ClassView.Span × ByteArray)) ×
  List (Option (List VersionReference.Binding))

def mapBody (f : ByteArray → ByteArray) (value : Body) : Body :=
  (value.1.map (Array.map fun (t,n) => (t,if t == 1 then f n else n)),
   value.2.1.map (List.map fun (n,req) => (f n,req)),
   value.2.2.1, value.2.2.2.1,
   value.2.2.2.2.map (Option.map (List.map (VersionReference.mapBinding f))))

abbrev Value := List ClassView.ObjectValue × Body

def mapNames (f : ByteArray → ByteArray) (value : Value) : Value := (value.1,mapBody f value.2)

abbrev applyRename (pairs : List Names) := mapNames (rename pairs)

private theorem mapBinding_id (b : VersionReference.Binding) : VersionReference.mapBinding id b = b := by
  cases b with
  | imported r => rfl
  | exact raw selected => cases selected <;> rfl

private theorem mapBinding_comp (f g : ByteArray → ByteArray) (b : VersionReference.Binding) :
    VersionReference.mapBinding (g ∘ f) b = VersionReference.mapBinding g (VersionReference.mapBinding f b) := by
  cases b with
  | imported r => rfl
  | exact raw selected => cases selected <;> rfl

theorem mapNames_id (v : Value) : mapNames id v = v := by
  have h : VersionReference.mapBinding id = id := funext mapBinding_id
  rcases v with ⟨objects,val⟩
  simp [mapNames,mapBody,h]

theorem mapNames_comp (f g : ByteArray → ByteArray) (v : Value) :
    mapNames (g ∘ f) v = mapNames g (mapNames f v) := by
  have h : VersionReference.mapBinding (g ∘ f) = VersionReference.mapBinding g ∘ VersionReference.mapBinding f :=
    funext (mapBinding_comp f g)
  simp only [mapNames,mapBody,h]
  simp +contextual [Function.comp_def,List.map_map]

theorem source_action (s : Source) (pairs : List Names) :
    s.meaning pairs = applyRename pairs (s.meaning []) := by
  have empty (n : ByteArray) : rename [] n = n := rfl
  simp [Source.meaning,applyRename,mapNames,mapBody,meaning,empty,List.map_map,Function.comp_def]
  intro a _
  cases a.symbols.table? <;> simp [VersionReference.bindings_action _ _ pairs]

theorem source_ext {a b : Source} (eq : a.meaning [] = b.meaning []) (pairs : List Names) :
    a.meaning pairs = b.meaning pairs := by
  rw [source_action a pairs,source_action b pairs,eq]

theorem check_action (a b : Source) (h : elect dst = .ok (some b)) :
    checkElected (some a) dst pairs =
      ClassView.need (applyRename pairs (a.meaning []) == b.meaning []) "mapped dependency or GNU version meaning changed" := by
  simp [checkElected,h,source_action a pairs,Bind.bind,Except.bind]

end Patchelf.Elf.MappedRequirements

#print axioms Patchelf.Elf.MappedRequirements.source_action
#print axioms Patchelf.Elf.MappedRequirements.source_ext

#print axioms Patchelf.Elf.MappedRequirements.check_action

#print axioms Patchelf.Elf.MappedRequirements.mapNames_id
#print axioms Patchelf.Elf.MappedRequirements.mapNames_comp
