import RowTransport
open Patchelf.Elf ClassView MappedPathSet
namespace FixedOrigin.GrowingNames.Transport

/-- A pointwise resource for two ordered interpretations. Length matters
when the original has duplicate roles. -/
abbrev Along (p : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ i (lo : i < xs.length) (hi : i < ys.length), p xs[i] ys[i]

theorem Along.mapped {p : α → β → Prop} {xs : List α} {ys : List β} {f : β → γ} {g : α → γ}
    (h : Along p xs ys) (law : ∀ a b, p a b → f b = g a) : ys.map f = xs.map g := by
  apply List.ext_getElem (by simpa using h.1.symm)
  intro i hy hx
  simpa only [List.getElem_map] using law _ _ (h.2 i (by simpa using hx) (by simpa using hy))

def seek (refs : PathStrings) := refs.filter fun x => !pathTag x.1

theorem seek_change (text : ByteArray) (xs : PathStrings) : seek (xs.map (change text)) = seek xs := by
  apply Array.toList_inj.mp
  simp only [seek,Array.toList_filter,Array.toList_map]
  induction xs.toList with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | mk tag val =>
      simp only [List.map_cons,List.filter_cons,ih]
      by_cases h : tag = 29
      · subst tag; rfl
      · simp [change,h]

abbrev RolePair (text : ByteArray) (a b : PathNameRole) := RoleFacts text a b ∧ b.symbols = a.symbols
abbrev WorldPair (text : ByteArray) (a b : Nat × List PathNameRole) :=
  b.1 = a.1 ∧ Along (RolePair text) a.2 b.2

def projectedRefs (r : PathNameRole) := seek r.strings ++ paths r.strings
def requestedRefs (text : ByteArray) (r : PathNameRole) := seek r.strings ++ #[(29,some text)]

theorem role_refs {a b : PathNameRole} (h : RolePair text a b) : projectedRefs b = requestedRefs text a := by
  simp only [projectedRefs,requestedRefs,h.1.1,seek_change,h.1.2.1]

theorem fold_roles {s t : PathNameSource} (plain : text.isEmpty = false) (decl : t.symbols = s.symbols)
    (linked : Along (RolePair text) s.linked.toList t.linked.toList)
    (worlds : Along (WorldPair text) s.worlds t.worlds) :
    normalize t.meaning = setMeaning s.meaning text false ∧ policies t = policies s := by
  have refs : t.linked.map projectedRefs = s.linked.map (requestedRefs text) := by
    apply Array.toList_inj.mp
    simpa only [Array.toList_map] using linked.mapped (fun _ _ => role_refs)
  have rs : t.worlds.map (fun w => (w.1,w.2.map projectedRefs)) =
      s.worlds.map (fun w => (w.1,w.2.map (requestedRefs text))) :=
    worlds.mapped fun _ _ h => Prod.ext h.1 (h.2.mapped fun _ _ => role_refs)
  have syms : t.worlds.map (fun w => (w.1,w.2.map (·.symbols))) =
      s.worlds.map (fun w => (w.1,w.2.map (·.symbols))) :=
    worlds.mapped fun _ _ h => Prod.ext h.1 (h.2.mapped fun _ _ p => p.2)
  have lp : t.linked.map retainPolicy = s.linked.map retainPolicy := by
    apply Array.toList_inj.mp
    simpa only [Array.toList_map] using linked.mapped (fun _ _ h => h.1.2.2)
  have wp : t.worlds.map (fun w => (w.1,w.2.map retainPolicy)) =
      s.worlds.map (fun w => (w.1,w.2.map retainPolicy)) :=
    worlds.mapped fun _ _ h => Prod.ext h.1 (h.2.mapped fun _ _ p => p.1.2.2)
  constructor
  · simp only [normalize,setMeaning,mapStrings,PathNameSource.meaning,Array.map_map,List.map_map,Function.comp_def,
      plain,Bool.false_and,Bool.false_eq_true,if_false]
    exact (PathNameMeaning.mk.injEq ..).mpr ⟨Prod.ext decl syms,refs,rs⟩
  · exact Prod.ext lp wp
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.fold_roles
