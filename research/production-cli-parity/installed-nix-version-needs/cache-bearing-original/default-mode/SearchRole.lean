import RoleOutcome
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace Patchelf.Research.SearchRole
open RoleOutcome
abbrev Row := Nat × Nat
def modeTag (force : Bool) : Nat := if force then 15 else 29
def retag (force : Bool) (r : Row) : Row := (if pathTag r.1 then modeTag force else r.1,r.2)
private def refAt (b : ByteArray) (r : Row) : Option (Nat × Option ByteArray) :=
  if pathStringTag r.1 then some (r.1,(StringTable.mk b).lookup r.2) else none

def Readable (b : ByteArray) (rows : Rows) := ∀ r ∈ rows, pathStringTag r.1 = true →
  pathTag r.1 = false → ((StringTable.mk b).lookup r.2).isSome = true

private def step (pool : ByteArray) (r : Row) (refs : PathStrings) : Except String (ForInStep PathStrings) := do
  let (tag,index) := r
  if pathStringTag tag then
    let text := (StringTable.mk pool).lookup index
    need (text.isSome || tag == 15 || tag == 29) "invalid retained dynamic string"
    return .yield (refs.push (tag,text))
  return .yield refs

private theorem loop (pool : ByteArray) (rs : List Row) (valid : Readable pool rs.toArray) (acc : PathStrings) :
    forIn rs acc (step pool) = .ok (acc ++ (rs.filterMap (refAt pool)).toArray) := by
  induction rs generalizing acc with
  | nil => simp [pure,Except.pure]
  | cons r tail ih =>
    rcases r with ⟨t,k⟩
    have rest : Readable pool tail.toArray := fun x mem => valid x (by simpa using Or.inr (List.mem_toArray.mp mem))
    cases hs : pathStringTag t with
    | false => simp [List.forIn_cons,step,hs,refAt,ih rest,bind,pure,Except.bind,Except.pure]
    | true =>
      have ok : (((StringTable.mk pool).lookup k).isSome || t == 15 || t == 29) = true := by
        cases hp : pathTag t with
        | false => simp [valid (t,k) (by simp) hs hp]
        | true => simp only [pathTag] at hp; simp only [Bool.or_assoc,hp,Bool.or_true]
      simp [List.forIn_cons,step,hs,ok,refAt,need,ih rest,bind,pure,Except.bind,Except.pure,-Array.append_singleton,Array.push_eq_append,Array.append_assoc]

theorem refs (pool : ByteArray) (rows : Rows) (valid : Readable pool rows) :
    pathRoleStrings pool rows = .ok (rows.filterMap (refAt pool)) := by
  cases rows with | mk rs =>
  unfold pathRoleStrings
  change (forIn rs.toArray #[] (step pool) >>= fun x => pure x) = _
  rw [List.forIn_toArray]
  simp [loop pool rs valid,bind,pure,Except.bind,Except.pure]

private theorem filterCongr (xs : Array α) (f g : α → Option β) (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  apply Array.toList_inj.mp
  simp only [Array.toList_filterMap]
  have go (ys : List α) (all : ∀ x ∈ ys, f x = g x) : ys.filterMap f = ys.filterMap g := by
    induction ys with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.filterMap_cons,all x (by simp),ih (fun z m => all z (by simp [m]))]
  exact go _ (fun x m => h x (Array.mem_toList_iff.mp m))

private theorem hasTag (rows : Rows) (b : ByteArray) (r : Row) (m : r ∈ rows) :
    (rows.filterMap (refAt b)).any (fun x => x.1 == r.1) = pathStringTag r.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨z,hz,tag⟩
    obtain ⟨q,_,hq⟩ := Array.mem_filterMap.mp hz
    unfold refAt at hq
    split at hq
    next ok =>
      cases hq
      simpa only [← beq_iff_eq.mp tag] using ok
    next => contradiction
  · intro ok
    exact ⟨(r.1,(StringTable.mk b).lookup r.2),Array.mem_filterMap.mpr ⟨r,m,by simp [refAt,ok]⟩,BEq.rfl⟩

private def record (r : Row) : Option Row :=
  if [5,10].contains r.1 || pathStringTag r.1 then none
  else some (r.1,if [3,4,6,7,12,13,17,23,25,26,32,34,36,
      0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains r.1 then 0 else r.2)
private theorem pol (rows : Rows) (b : ByteArray) :
    policy rows (rows.filterMap (refAt b)) = rows.filterMap record := by
  unfold policy
  apply filterCongr
  intro r m
  simp only [hasTag rows b r m,record]
private theorem reg {t : Nat} (h : pathTag t = true) : pathStringTag t = true := by
  simp only [pathTag,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl <;> decide


def Expected (old new text : ByteArray) (rows : Rows) := ∀ r ∈ rows, pathStringTag r.1 = true →
    (StringTable.mk new).lookup r.2 = if pathTag r.1 then some text else (StringTable.mk old).lookup r.2

theorem selected (force : Bool) (old new text : ByteArray) (rows : Rows)
    (one : (rows.filter (fun r => pathTag r.1)).size = 1)
    (valid : Readable old rows) (look : Expected old new text rows) (nonempty : text.isEmpty = false) :
    ∃ x y, pathRoleStrings old rows = .ok x ∧ pathRoleStrings new (rows.map (retag force)) = .ok y ∧
      left text force rows x = right (rows.map (retag force)) y := by
  have p15 : pathTag (modeTag force) = true := by cases force <;> rfl
  have s15 : pathStringTag (modeTag force) = true := by cases force <;> rfl
  have valid' : Readable new (rows.map (retag force)) := by
    intro q mem checked notPath
    obtain ⟨r,m,rfl⟩ := Array.mem_map.mp mem
    cases hp : pathTag r.1 with
    | true => simp only [retag,hp,↓reduceIte,p15,Bool.true_eq_false] at notPath
    | false =>
      simp only [retag,hp,Bool.false_eq_true,↓reduceIte] at checked ⊢
      rw [look r m checked,hp]
      exact valid r m checked hp
  refine ⟨_,_,refs old rows valid,refs new _ valid',?_⟩
  have kept : (rows.filterMap (refAt old)).filter (fun r => !pathTag r.1) =
      ((rows.map (retag force)).filterMap (refAt new)).filter (fun r => !pathTag r.1) := by
    simp only [Array.filter_filterMap,Array.filterMap_map]
    apply filterCongr
    intro r m
    cases hp : pathTag r.1 with
    | true => simp [retag,hp,reg hp,refAt,p15,s15,Option.filter]
    | false =>
      cases hs : pathStringTag r.1 with
      | false => simp [retag,hp,hs,refAt]
      | true => simp [retag,hp,hs,refAt,look r m hs]
  have chosen : paths ((rows.map (retag force)).filterMap (refAt new)) = #[(modeTag force,some text)] := by
    have each : paths ((rows.map (retag force)).filterMap (refAt new)) =
        (rows.filter (fun r=> pathTag r.1)).map (fun _ => (modeTag force,some text)) := by
      simp only [paths,Array.filter_filterMap,Array.filterMap_map]
      rw [←Array.filterMap_eq_map (f:=fun (_:Row) => ((modeTag force,some text) : Nat × Option ByteArray)) rfl, Array.filterMap_filter]
      apply filterCongr
      intro r m
      cases hp : pathTag r.1 with
      | false => cases hs : pathStringTag r.1 <;> simp [retag,hp,hs,refAt,Option.filter]
      | true => simp [retag,hp,refAt,look r m (reg hp),p15,s15,Option.filter]
    rw [each,Array.map_const',one]
    rfl
  have num : rows.filterMap record = (rows.map (retag force)).filterMap record := by
    rw [Array.filterMap_map]
    apply filterCongr
    intro r _
    cases hp : pathTag r.1 with
    | false => simp [retag,hp]
    | true => simp [record,retag,hp,reg hp,s15]
  simp only [left,right,↓reduceIte,nonempty,Bool.false_and,Bool.false_eq_true,kept,chosen,pol,num,modeTag]

end Patchelf.Research.SearchRole
