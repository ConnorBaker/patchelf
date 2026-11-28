import ElfTheory.FirstPathPublication
/- Re-elaborate the former file setters beside their current definitions. The ordinary
    regression verifies the four prior decision bodies against their original git source. -/
namespace AssignmentAudit
open ElfTheory ElfTheory.Addition Editor Editor.Header Acquisition

def changesSoname? (src name : ByteArray) : Option Bool := do
  let _ ← (Editor.Header.check src).toOption
  if (← ((format src).read src 16 2).toOption) != 3 then return false
  return !(← soname src).all (fun lines => lines.getLast? == some name)

def setSoname? (src name : ByteArray) : Option ByteArray := do
  if ← changesSoname? src name then
    return (← prepare? src [name] .soname).rows.output
  return src

def pathAction? (src name : ByteArray) (force : Bool) : Option (PathAction src) := do
  let o ← Removal.original? src
  let s := pathSelection force
  let here := NeededRead.values o.rows s.tag
  let other := NeededRead.values o.rows (pathSelection (!force)).tag
  guard (other.isEmpty || (here.isEmpty && other.length == 1))
  let fixed := fun _ : Unit => do return (← s.read o).all (fun xs => xs.getLast? == some name)
  if other.isEmpty && !here.isEmpty then
    if ← fixed () then return .ordinary false (by simp)
  let ⟨cache,read⟩ ← (ResolutionNote.inspect src).toOption.attach
  if here.isEmpty && other.isEmpty && name.isEmpty then
    return if cache = ⟨none,[]⟩ then .ordinary false (by simp) else .clear
  if free : cache = ⟨none,[]⟩ then
    return .ordinary true (fun _ => (ResolutionNote.state_fst _).trans (read.trans (congrArg some free)))
  if ← fixed () then
    guard (!other.isEmpty && (ResolutionNote.state src).2.isSome)
    return .keepNote
  guard ((!here.isEmpty || !other.isEmpty) && (← agreedPath? src) != name)
  return .invalidate

def setPath? (src name : ByteArray) (force := false) : Option ByteArray := do
  match ← pathAction? src name force with
  | .ordinary false _ => return src
  | .clear => CachedReplacement.removePaths? src
  | .invalidate => invalidated? src name force
  | .keepNote => (writePath? src name force none).map Subtype.val
  | .ordinary true _ => (writePath? src name force (direct? src name force)).map Subtype.val


private theorem last_test (xs : List (List ByteArray)) (n : ByteArray) :
  (xs.map (fun x => x.dropLast ++ [n]) == xs) = (xs.all fun x => x.getLast? == some n) := by
  apply Bool.eq_iff_iff.mpr
  have one (x : List ByteArray) : x.getLast? = some n ↔ x.dropLast ++ [n] = x := by
    rw [List.getLast?_eq_some_iff]
    exact ⟨fun ⟨ys,h⟩ => by simp [h], fun h => ⟨_,h.symm⟩⟩
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [one] using and_congr (one x).symm ih

private theorem stable_test (o : Removal.Original src fmt) (s : Selection) (last : s ≠ .needed) (n : ByteArray) :
    s.fixed? o n = (do return (← s.read o).all (fun x => x.getLast? == some n)) := by
  cases h : s.read o <;> simp [Selection.fixed?,h]
  cases s <;> first | contradiction | exact last_test _ _

set_option maxRecDepth 12000 in
theorem path_gate (fmt : editFormat src = true) :
    Addition.pathAction? src n force = pathAction? src n force := by
  have last : pathSelection force ≠ .needed := by cases force <;> decide
  unfold Addition.pathAction? pathAction?
  generalize hf : (!editFormat src) = f
  have zero : f = false := by simp_all
  clear hf
  subst f
  simp [fmt,stable_test _ _ last,guard]

theorem soname_gate (fmt : editFormat src = true) :
    Addition.changesSoname? src n = changesSoname? src n := by
  unfold Addition.changesSoname? changesSoname?
  generalize hf : (!editFormat src) = f
  have zero : f = false := by simp_all
  clear hf
  subst f
  simp [fmt,soname,stable_test _ _ (by decide : Selection.soname ≠ .needed),
    Selection.read,Selection.rows,Selection.tag,guard,Option.bind_assoc]

theorem path_same (fmt : editFormat src = true) :
    Addition.setPath? src n force = setPath? src n force := by
  cases h : pathAction? src n force with
  | none => simp [Addition.setPath?,setPath?,path_gate fmt,h]
  | some a => cases a <;> simp [Addition.setPath?,setPath?,path_gate fmt,h] <;> rename_i b _ <;> cases b <;> rfl

theorem soname_same (fmt : editFormat src = true) :
    Addition.setSoname? src n = setSoname? src n := by simp [Addition.setSoname?,setSoname?,soname_gate fmt]


theorem prefix_fmt (src : ByteArray) : editFormat ((Area.mk 0 64).bytes src) = editFormat src := by
  have byte (i : Nat) (h : i < 64) : (src.extract 0 64)[i]? = src[i]? := by
    change (src.extract 0 64).data[i]? = src.data[i]?
    simp [ByteArray.data_extract,Array.getElem?_extract]
    omega
  simp [editFormat,Area.bytes,Area.stop,byte _ (by decide : 4 < 64),byte _ (by decide : 5 < 64)]

theorem unsupported (fmt : editFormat src = false) : Removal.original? src = none := by
  have dir : ((Removal.roots src.size).run.run src).toOption = none := by
    unfold Removal.roots
    rw [reading_bind]
    change (do let h ← (.ok ((Area.mk 0 64).bytes src) : Except String ByteArray); _).toOption = none
    simp [Except.bind,bind,prefix_fmt,fmt]
    rfl
  simp [Removal.original?,dir,Option.attach]


theorem old_path_miss (fmt : editFormat src = false) : setPath? src n force = none := by
  simp [setPath?,pathAction?,unsupported fmt]

theorem soname_extends (prior : setSoname? src n = some b) : Addition.setSoname? src n = some b := by
  cases fmt : editFormat src with
  | true => simpa [soname_same fmt] using prior
  | false =>
    unfold setSoname? changesSoname? at prior
    unfold Addition.setSoname? Addition.changesSoname?
    cases c : (check src).toOption <;> simp [c] at prior ⊢
    cases t : ((format src).read src 16 2).toOption <;> simp [t] at prior ⊢
    rename_i k
    by_cases shared : k = 3
    · simp [shared,soname,unsupported fmt] at prior
    · simpa [shared] using prior

def oldFirst? (src name : ByteArray) (force : Bool) :=
  setPath? src name force <|> if force then none else (FirstPath.choose? src name).map FirstPath.Plan.output

private theorem no_paths {o : Removal.Original src true}
    (picked : FirstPath.original? src n = some (o,pool)) :
    NeededRead.values o.rows 15 = [] ∧ NeededRead.values o.rows 29 = [] := by
  have yes : o.rows.all (fun r => r.1 != 15 && r.1 != 29) = true := by
    cases h : o.rows.all (fun r => r.1 != 15 && r.1 != 29) with
    | true => rfl
    | false => simp [FirstPath.original?,o.selected,h,guard,failure] at picked
  rw [List.all_eq_true] at yes
  have absent (k : Nat) (which : k = 15 ∨ k = 29) : NeededRead.values o.rows k = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨t,i⟩ mem
    have neither := yes (t,i) mem
    rcases which with rfl | rfl <;> simp_all
  exact ⟨absent _ (.inl rfl),absent _ (.inr rfl)⟩

theorem unopposed (fmt : editFormat src = false) {p : FirstPath.Plan src n}
    (win : FirstPath.choose? src n = some p) : Addition.setPath? src n false = none := by
  cases sel : FirstPath.original? src n with
  | none => simp [FirstPath.choose?,sel] at win
  | some pair =>
    obtain ⟨o,pool⟩ := pair
    obtain ⟨noR,noRun⟩ := no_paths sel
    unfold Addition.setPath? Addition.pathAction?
    generalize h : (!editFormat src) = f
    have one : f = true := by simp_all
    clear h
    subst f
    simp [o.selected,pathSelection,Selection.tag,noR,noRun,fmt,guard,failure]

theorem first_extends (prior : oldFirst? src n force = some b) : FirstPath.set? src n force = some b := by
  cases fmt : editFormat src with
  | true => simpa [FirstPath.set?,oldFirst?,path_same fmt] using prior
  | false =>
    cases force with
    | true => simp [oldFirst?,old_path_miss fmt] at prior
    | false =>
      cases win : FirstPath.choose? src n with
      | none => simp [oldFirst?,old_path_miss fmt,win] at prior
      | some p => simpa [FirstPath.set?,oldFirst?,old_path_miss fmt,unopposed fmt win,win] using prior

/-- Outside the former writer domain, each newly admitted assignment returns the exact input. -/
theorem path_read_only (fmt : editFormat src = false) (admitted : Addition.setPath? src n force = some b) : b = src := by
  unfold Addition.setPath? Addition.pathAction? at admitted
  generalize h : (!editFormat src) = f at admitted
  have one : f = true := by simp_all
  clear h
  subst f
  cases inp : Removal.original? src true with
  | none => simp [inp] at admitted
  | some o =>
    by_cases here : NeededRead.values o.rows (pathSelection force).tag = [] <;>
      by_cases other : NeededRead.values o.rows (pathSelection (!force)).tag = [] <;>
      cases fixed : (pathSelection force).fixed? o n with
      | none => simp_all [failure,guard]
      | some answer => cases answer <;> simp_all [failure,guard]
    all_goals first | exact admitted.symm | split at admitted <;> simp_all


theorem soname_read_only (fmt : editFormat src = false) (admitted : Addition.setSoname? src n = some b) : b = src := by
  unfold Addition.setSoname? Addition.changesSoname? at admitted
  generalize h : (!editFormat src) = f at admitted
  have one : f = true := by simp_all
  clear h
  subst f
  cases header : (check src).toOption <;> simp [header] at admitted
  cases type : ((format src).read src 16 2).toOption <;> simp [type] at admitted
  rename_i kind
  by_cases shared : kind = 3
  · cases o : Removal.original? src true with
    | none => simp [shared,o] at admitted
    | some f =>
      cases v : Selection.soname.fixed? f n with
      | none => simp [shared,o,v] at admitted
      | some same => cases same <;> simp [shared,o,v,fmt,guard,failure] at admitted; exact admitted.symm
  · simpa [shared] using admitted.symm

end AssignmentAudit
