import Editor.SearchPath
open Editor.SearchPath
namespace FirstProvider

abbrev State := (List ByteArray) × (Array ByteArray)
private def yes (probe : ByteArray → Bool) (dir name : ByteArray) := probe (dir.push 47 ++ name)
private def filtered (probe : ByteArray → Bool) (d : ByteArray) (ns : List ByteArray) :=
  ns.filter fun n => !(yes probe d n)
private def step (probe : ByteArray → Bool) (s : State) (d : ByteArray) : State :=
  if d[0]? != some 47 then ⟨s.1,s.2.push d⟩ else
    let rest := filtered probe d s.1
    if rest.length == s.1.length then s else ⟨rest,s.2.push d⟩
def render (ds : Array ByteArray) : ByteArray :=
  if ds.size == 1 && ds[0]! == ByteArray.empty then ":".toUTF8
  else (ds.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty

private theorem aux (f : α → Bool) (xs acc : List α) :
    List.filterAuxM (m := Id) f xs acc = (xs.filter f).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [List.filterAuxM,List.filter,h,ih] <;> rfl

theorem calculation (p : ByteArray → Bool) (path : ByteArray) (ns : List ByteArray) :
    shrink (m := Id) p path ns [] =
      render (((components path true).foldl (step p) ⟨ns,#[]⟩).2) := by
  simp only [shrink,shrinkDirs,List.isEmpty_nil,Bool.true_or,Bool.not_true,Bool.false_eq_true,ite_false,
    Bool.true_and,ite_true]
  generalize components path true = ds
  generalize (⟨ns,#[]⟩ : State) = s
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forIn_cons,List.foldl_cons]
    have hf : ∀ ns : List ByteArray, (ns.filterM (m := Id) (fun n => return !(← p (d.push 47 ++ n)))) = filtered p d ns := by
      intro ns
      change (List.filterAuxM (m := Id) (fun n => !p (d.push 47 ++ n)) ns []).reverse = _
      rw [aux,List.append_nil,List.reverse_reverse]; rfl
    simp only [hf, step]
    by_cases here : d[0]? = some 47 <;> by_cases same : (filtered p d s.1).length = s.1.length <;>
      simp [here,same,Bind.bind,Pure.pure] at * <;> apply ih

private theorem selected (p : ByteArray → Bool) (hit : ByteArray → Bool) (name : ByteArray)
    (dirs : List ByteArray) (absolute : ∀ d ∈ dirs, d[0]? = some 47 → hit d = yes p d name)
    (s : State) (live : name ∈ s.1 ∨ (s.2.toList.find? hit).isSome) :
    ((dirs.foldl (step p) s).2.toList.find? hit) = (s.2.toList ++ dirs).find? hit := by
  induction dirs generalizing s with
  | nil => simp
  | cons d ds ih =>
    have exactHere := absolute d (by simp)
    have rest := fun (x : ByteArray) (h : x ∈ ds) => absolute x (List.mem_cons_of_mem d h)
    have nodrop (h : (filtered p d s.1).length = s.1.length) (hn : name ∈ s.1) :
        yes p d name = false := by
      have keep := (List.length_filter_eq_length_iff.mp h) name hn
      simpa only [Bool.not_eq_true'] using keep
    have update : ((step p s d).2.toList.find? hit) = (s.2.toList ++ [d]).find? hit ∧
        (name ∈ (step p s d).1 ∨ ((step p s d).2.toList.find? hit).isSome) := by
      rcases s with ⟨ns,kept⟩
      by_cases hd : d[0]? = some 47 <;> by_cases same : (filtered p d ns).length = ns.length <;>
        cases hh : hit d <;> cases found : kept.toList.find? hit <;>
        simp only [step,hd,bne_iff_ne,beq_iff_eq,same,
          ↓reduceIte,List.find?_append,List.find?_cons,hh,List.find?_nil,
          Bool.false_eq_true,found,Option.or_some,Option.none_or,Option.some_or,
          Option.isSome_some,Option.isSome_none,or_true,or_false] at live ⊢ <;>
        simp_all [filtered,yes] <;>
        (rw [show Array.find? hit kept = none from Array.find?_eq_none.mpr (by simpa using found)]; rfl)
    rw [List.foldl_cons,ih rest _ update.2,List.find?_append,update.1,← List.find?_append, List.append_assoc]
    rfl

theorem first_selected (p : ByteArray → Bool) (hit : ByteArray → Bool) (name : ByteArray)
    (dirs : List ByteArray) (absolute : ∀ d ∈ dirs, d[0]? = some 47 → hit d = yes p d name)
    (ns : List ByteArray) (mem : name ∈ ns) :
    ((dirs.foldl (step p) ⟨ns,#[]⟩).2.toList.find? hit) = dirs.find? hit := by
  simpa using selected p hit name dirs absolute ⟨ns,#[]⟩ (.inl mem)

theorem closed (ok : ByteArray → Prop) (p : ByteArray → Bool) (ds : List ByteArray) (s : State)
    (good : ∀ d ∈ ds, ok d) (init : ∀ d ∈ s.2.toList, ok d) :
    ∀ d ∈ (ds.foldl (step p) s).2.toList, ok d := by
  induction ds generalizing s with
  | nil => exact init
  | cons d ds ih =>
    apply ih _ (fun x hx => good x (by simp [hx]))
    rcases s with ⟨pending,kept⟩
    have here := good d (by simp)
    simp only [step]; split <;> first | split | skip
    all_goals simp_all <;> grind

end FirstProvider
