import Editor.SearchPath.FirstProvider

/-! The original path, direct NEEDED name and provider answers determine the first
eligible directory in the restricted output when no admitted component is empty.
Relative directories bypass prefix matching. A stable absolute probe interprets
one name within this directory sequence. The loader's environment, tag priority
and indirect dependencies require their own readings.

From the editor Lake package, elaborate this file with `lake env lean`.
The independent counterexample at the end uses only the ordinary definitions. -/

namespace RestrictedProvider
open Editor.SearchPath FirstProvider
private abbrev colon := ([58] : List UInt8).toByteArray

def eligible (prefixes : List ByteArray) (d : ByteArray) :=
  (!d.isEmpty && d[0]? != some 47) || prefixes.any fun p => d.extract 0 p.size == p

private theorem steps (p : ByteArray → Bool) (prefixes ds : List ByteArray)
    (restricted : prefixes.isEmpty = false)
    (nonempty : ∀ d ∈ ds, eligible prefixes d → d.isEmpty = false) (s : Selection) :
    ds.foldl (visit (m := Id) p prefixes none) s =
      (ds.filter (eligible prefixes)).foldl (visit (m := Id) p [] none) s := by
  rw [List.foldl_filter]
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (fun x hx => nonempty x (by simp [hx]))]
    congr 1
    have h := nonempty d (by simp)
    cases e : d.isEmpty <;> cases a : d[0]? != some 47 <;>
      cases b : prefixes.any (fun p => d.extract 0 p.size == p) <;>
      simp [visit,restricted,eligible,e,a,b] at h ⊢ <;> rfl

/-- After the first nonempty component, both renderers emit a colon at every join. -/
private theorem joining (ds : List ByteArray) (pre : ByteArray) (ne : pre.isEmpty = false) :
    ds.foldl append pre = (ds.flatMap (fun d => [colon,d])).foldl (· ++ ·) pre ∧
    (ds.foldl append pre).isEmpty = false := by
  induction ds generalizing pre with
  | nil => exact ⟨rfl,ne⟩
  | cons d ds ih =>
    have hn : (pre.push 58 ++ d).isEmpty = false := by
      simp [ByteArray.isEmpty]
    simpa [append,ne, List.foldl_append,colon] using ih _ hn

private theorem encoded (ds : Array ByteArray) (nz : ∀ d ∈ ds.toList, d.isEmpty = false) :
    ds.foldl append .empty = render ds := by
  rw [← Array.foldl_toList]
  rcases ds with ⟨ds⟩
  cases ds with
  | nil => rfl
  | cons d ds =>
    have inter (ds : List ByteArray) (d : ByteArray) : (d::ds).intersperse colon =
        d :: ds.flatMap (fun x => [colon,x]) := by
      induction ds generalizing d with
      | nil => rfl
      | cons a as ih => rw [List.intersperse_cons_cons,ih]; rfl
    have ⟨join,last⟩ := joining ds d (nz _ (by simp))
    change _ = if (((d :: ds).intersperse colon).foldl (· ++ ·) ByteArray.empty).isEmpty && true then colon else ((d :: ds).intersperse colon).foldl (· ++ ·) ByteArray.empty
    rw [inter]
    simp only [List.foldl_cons,ByteArray.empty_append,←join,last,Bool.false_and,Bool.false_eq_true,ite_false]
    rfl

/-- No accepted empty directory occurs if every supplied prefix contains a byte. -/
theorem noEmpty (prefixes : List ByteArray) (h : ByteArray.empty ∉ prefixes)
    (d : ByteArray) (accepted : eligible prefixes d) : d.isEmpty = false := by
  cases eq : d.isEmpty with
  | false => rfl
  | true =>
    have empty : d = .empty := by simpa [ByteArray.isEmpty] using eq
    subst d
    have absent (p : ByteArray) (mem : p ∈ prefixes) : p ≠ .empty := fun e => h (e ▸ mem)
    simp [eligible,show ByteArray.empty.isEmpty = true from rfl,List.any_eq_true] at accepted
    obtain ⟨p,mem,eq⟩ := accepted
    exact False.elim (absent _ mem (eq.symm.trans (by simp [ByteArray.extract_eq_empty_iff])))

private theorem split_clean (xs : List UInt8) : ∀ d ∈ xs.splitOn 58, (58 : UInt8) ∉ d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split <;> rename_i h
    · simpa using ih
    · cases parts : xs.splitOn 58 with
      | nil => simp [List.modifyHead]
      | cons a as =>
        have hx : x ≠ 58 := by simpa using h
        simp [parts] at ih
        simpa [List.modifyHead, hx.symm,ih.1] using ih.2

private theorem clean (path : ByteArray) : ∀ d ∈ components path false, (58 : UInt8) ∉ d.data.toList := by
  unfold components
  split
  · simp
  · intro d hd
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hd
    apply split_clean
    split at hx <;> first | exact List.dropLast_subset _ hx | exact hx

/-- Restrict the existing first-provider law to allowed directories, where changing
the eligible set can elect a different original provider. -/
theorem first_shrink (path : ByteArray) (prefixes needed : List ByteArray) (probe : ByteArray → Bool)
    (name : ByteArray) (hit : ByteArray → Bool) (restricted : prefixes.isEmpty = false)
    (required : name ∈ needed)
    (nz : ∀ d ∈ components path false, eligible prefixes d → d.isEmpty = false)
    (stable : ∀ d ∈ (components path false).filter (eligible prefixes),
      d[0]? = some 47 → hit d = probe (d.push 47 ++ name)) :
    (directories (shrink (m := Id) probe path needed prefixes)).find? hit =
      ((components path false).filter (eligible prefixes)).find? hit := by
  let ds := (components path false).filter (eligible prefixes)
  let kept := (ds.foldl (visit (m := Id) probe [] none) (needed,#[])).2
  have read : shrink (m := Id) probe path needed prefixes = kept.foldl append .empty := by
    simp only [shrink,shrinkDirs,restricted,Bool.false_eq_true,ite_false]
    change ((components path false).foldlM (m := Id) (visit probe prefixes none) (needed,#[])).2.foldl append ByteArray.empty = _
    have eq := steps probe prefixes (components path false) restricted nz (needed,#[])
    rw [List.foldl_eq_foldlM] at eq
    exact congrArg (fun x : Selection => x.2.foldl append ByteArray.empty) eq
  have all := fun (P : ByteArray → Prop) (h : ∀ d ∈ ds, P d) => closed P probe ds (needed,#[]) h (by simp)
  rw [read,encoded _ (all _ (fun d hd => (nz _ (List.mem_filter.mp hd).1 (List.mem_filter.mp hd).2))),
      rendered _ _ (all _ (fun d hd => clean path _ (List.mem_filter.mp hd).1))]
  exact first_selected probe hit name ds stable needed required

/-- An empty permitted prefix can let the empty component claim an absolute probe.
    If that component comes first the restricted byte renderer loses it. -/
private def both (p : ByteArray) := ["/libx".toUTF8,"/A/libx".toUTF8].contains p

example :
    let ds := components ":/A".toUTF8
    let prefixes := components ":".toUTF8
    let hit := fun d : ByteArray => both (d.push 47 ++ "libx".toUTF8)
    (ds.filter (eligible prefixes)).find? hit = some .empty ∧
      (directories (shrink (m := Id) both ":/A".toUTF8 ["libx".toUTF8] prefixes)).find? hit = none := by decide

example : (shrink (m := Id) (fun _ => true) "rel:/A:/B".toUTF8 ["libx".toUTF8]
    ["/B".toUTF8] : ByteArray) = "rel:/B".toUTF8 := by rfl

end RestrictedProvider
