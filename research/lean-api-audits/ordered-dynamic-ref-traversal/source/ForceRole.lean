import RoleOutcome
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace Patchelf.Research.ForceRole
open RoleOutcome
abbrev Row := Nat × Nat
def toRpath (r : Row) : Row := (if pathTag r.1 then 15 else r.1,r.2)
def Readable (b : ByteArray) (rows : Rows) := ∀ r ∈ rows, pathStringTag r.1 = true →
  pathTag r.1 = false → ((StringTable.mk b).lookup r.2).isSome = true

private theorem filter_ok (xs : List α) (f : α → Except ε (Option β)) (g : α → Option β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.filterMapM f = .ok (xs.filterMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMapM_cons,h x (by simp),List.filterMap_cons]
    cases g x <;> simp [ih (fun y m => h y (by simp [m])),bind,pure,Except.bind,Except.pure]

theorem refs (pool : ByteArray) (rows : Rows) (valid : Readable pool rows) :
    pathRoleStrings pool rows = .ok (rows.filterMap (pathStringRef pool)) := by
  rcases rows with ⟨xs⟩
  rw [pathRoleStrings,List.filterMapM_toArray]
  rw [filter_ok _ _ (pathStringRef pool)]
  · exact congrArg Except.ok List.filterMap_toArray.symm
  · intro ⟨t,k⟩ hm
    by_cases reg : pathStringTag t <;> simp only [pathStringRef,reg,↓reduceIte]
    · cases ht : (StringTable.mk pool).lookup k with
      | some b => rfl
      | none =>
        cases hp : pathTag t
        · simpa [ht] using valid (t,k) (by simpa using hm) reg hp
        · simp [hp,need,bind,pure,Except.bind,Except.pure]
    · rfl

private theorem filterCongr (xs : Array α) (f g : α → Option β) (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  simpa only [Array.filterMap_map, Function.id_comp] using congrArg (Array.filterMap id) (Array.map_congr_left h)

private theorem hasTag (rows : Rows) (b : ByteArray) (r : Row) (m : r ∈ rows) :
    (rows.filterMap (pathStringRef b)).any (fun x => x.1 == r.1) = pathStringTag r.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨z,hz,tag⟩
    obtain ⟨q,_,hq⟩ := Array.mem_filterMap.mp hz
    unfold pathStringRef at hq
    split at hq
    next ok =>
      cases hq
      simpa only [← beq_iff_eq.mp tag] using ok
    next => contradiction
  · intro ok
    exact ⟨(r.1,(StringTable.mk b).lookup r.2),Array.mem_filterMap.mpr ⟨r,m,by simp [pathStringRef,ok]⟩,BEq.rfl⟩

private def record (r : Row) : Option Row :=
  if [5,10].contains r.1 || pathStringTag r.1 then none
  else some (r.1,if [3,4,6,7,12,13,17,23,25,26,32,34,36,
      0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains r.1 then 0 else r.2)
private theorem pol (rows : Rows) (b : ByteArray) :
    policy rows (rows.filterMap (pathStringRef b)) = rows.filterMap record := by
  unfold policy
  apply filterCongr
  intro r m
  simp only [hasTag rows b r m,record]
private theorem reg {t : Nat} (h : pathTag t = true) : pathStringTag t = true := by
  simp only [pathTag,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl <;> decide


def Expected (old new text : ByteArray) (rows : Rows) := ∀ r ∈ rows, pathStringTag r.1 = true →
    (StringTable.mk new).lookup r.2 = if pathTag r.1 then some text else (StringTable.mk old).lookup r.2

theorem forced (old new text : ByteArray) (rows : Rows)
    (one : (rows.filter (fun r => pathTag r.1)).size = 1)
    (valid : Readable old rows) (look : Expected old new text rows) (nonempty : text.isEmpty = false) :
    ∃ x y, pathRoleStrings old rows = .ok x ∧ pathRoleStrings new (rows.map toRpath) = .ok y ∧
      left text true rows x = right (rows.map toRpath) y := by
  have p15 : pathTag 15 = true := rfl
  have s15 : pathStringTag 15 = true := rfl
  have valid' : Readable new (rows.map toRpath) := by
    intro q mem checked notPath
    obtain ⟨r,m,rfl⟩ := Array.mem_map.mp mem
    cases hp : pathTag r.1 with
    | true => simp only [toRpath,hp,↓reduceIte,p15,Bool.true_eq_false] at notPath
    | false =>
      simp only [toRpath,hp,Bool.false_eq_true,↓reduceIte] at checked ⊢
      rw [look r m checked,hp]
      exact valid r m checked hp
  refine ⟨_,_,refs old rows valid,refs new _ valid',?_⟩
  have kept : (rows.filterMap (pathStringRef old)).filter (fun r => !pathTag r.1) =
      ((rows.map toRpath).filterMap (pathStringRef new)).filter (fun r => !pathTag r.1) := by
    simp only [Array.filter_filterMap,Array.filterMap_map]
    apply filterCongr
    intro r m
    cases hp : pathTag r.1 with
    | true => simp [toRpath,hp,reg hp,pathStringRef,p15,s15,Option.filter]
    | false =>
      cases hs : pathStringTag r.1 with
      | false => simp [toRpath,hp,hs,pathStringRef]
      | true => simp [toRpath,hp,hs,pathStringRef,look r m hs]
  have chosen : paths ((rows.map toRpath).filterMap (pathStringRef new)) = #[(15,some text)] := by
    have each : paths ((rows.map toRpath).filterMap (pathStringRef new)) =
        (rows.filter (fun r=> pathTag r.1)).map (fun _ => (15,some text)) := by
      simp only [paths,Array.filter_filterMap,Array.filterMap_map]
      rw [←Array.filterMap_eq_map (f:=fun (_:Row) => ((15,some text) : Nat × Option ByteArray)) rfl, Array.filterMap_filter]
      apply filterCongr
      intro r m
      cases hp : pathTag r.1 with
      | false => cases hs : pathStringTag r.1 <;> simp [toRpath,hp,hs,pathStringRef,Option.filter]
      | true => simp [toRpath,hp,pathStringRef,look r m (reg hp),p15,s15,Option.filter]
    rw [each,Array.map_const',one]
    rfl
  have num : rows.filterMap record = (rows.map toRpath).filterMap record := by
    rw [Array.filterMap_map]
    apply filterCongr
    intro r _
    cases hp : pathTag r.1 with
    | false => simp [toRpath,hp]
    | true => simp [record,toRpath,hp,reg hp,s15]
  simp only [left,right,↓reduceIte,nonempty,Bool.false_and,Bool.false_eq_true,kept,chosen,pol,num]

end Patchelf.Research.ForceRole
