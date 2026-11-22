import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf Patchelf.Elf.ClassView

private theorem list_project (xs : List α) (f : α → Except String β) (g : β → γ) :
    xs.mapM (fun x => g <$> f x) = List.map g <$> xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,ih]
    cases h : f x <;> cases t : xs.mapM f <;> rfl

private theorem array_project (xs : Array α) (f : α → Except String β) (g : β → γ) :
    xs.mapM (fun x => g <$> f x) = Array.map g <$> xs.mapM f := by
  simp [Array.mapM_eq_mapM_toList, list_project, Functor.map_map]

theorem projectedSymbols (f : Format) (tab pool : ByteArray) :
    NameRefs.texts <$> StoredRunpath.namesWith f tab pool Prod.mk = StoredRunpath.names f tab pool := by
  unfold StoredRunpath.names StoredRunpath.namesWith NameRefs.texts
  rw [← array_project]
  congr 1
  funext i
  dsimp only
  by_cases zero : (f.field tab f.symbol (i*f.symbol.size) .name == 0) = true
  · simp only [zero,if_true]; rfl
  · simp only [zero, pure_bind]
    cases (StringTable.mk pool).lookup (f.field tab f.symbol (i*f.symbol.size) .name) <;> rfl

private def priorRows (pool : ByteArray) (rows : Array (Nat × Nat)) : Except String PathStrings := do
  let mut refs := #[]
  for (tag,index) in rows do
    if pathStringTag tag then
      let text := (StringTable.mk pool).lookup index
      need (text.isSome || tag == 15 || tag == 29) "invalid retained dynamic string"
      refs := refs.push (tag,text)
  return refs

private theorem collect (f : α → Except String (Option β)) (g : β → γ)
    (xs : List α) (acc : Array γ) :
    forIn xs acc (fun a s => do
      let o ← f a
      return ForInStep.yield (o.elim s fun b => s.push (g b))) =
    (fun bs => acc ++ (bs.map g).toArray) <$> xs.filterMapM f := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons,List.filterMapM_cons]
    cases h : f a with
    | error => rfl
    | ok o =>
      cases o with
      | none => simpa using ih acc
      | some b =>
        refine (ih (acc.push (g b))).trans ?_
        cases hx : xs.filterMapM f <;> simp [Except.map, Functor.map, Bind.bind, Except.bind,pure,Except.pure]

theorem projectedRows (pool : ByteArray) (rs : Array (Nat × Nat)) :
    priorRows pool rs = pathRoleStrings pool rs := by
  obtain ⟨xs⟩ := rs
  unfold priorRows pathRoleStrings pathRoleRefs readRefs
  simp only [List.forIn_toArray, List.filterMapM_toArray, Functor.map_map, bind_pure]
  let read := fun (a : Nat × Nat) => if pathStringTag a.1 then
    some <$> (do need (((StringTable.mk pool).lookup a.2).isSome || pathTag a.1) "invalid retained dynamic string"
                 return (a.1,a.2,(StringTable.mk pool).lookup a.2))
    else pure none
  have h := collect read (fun (t : Nat × Nat × Option ByteArray) => (t.1,t.2.2)) xs #[]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext a acc
    dsimp only [read]
    by_cases enrolled : pathStringTag a.1 = true
    · simp only [enrolled,if_true,pathTag,Bool.or_assoc,pure_bind]
      cases need (((StringTable.mk pool).lookup a.2).isSome || ((a.1 == 15) || (a.1 == 29))) "invalid retained dynamic string" <;> rfl
    · simp [enrolled]
  · simp [DynamicRefs.texts,read]
