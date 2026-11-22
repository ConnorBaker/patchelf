import PolicyPlacement
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot FixedOrigin.GrowingNames PrefixAdd.Reloc MappedPathSet
namespace CoupledPolicy
theorem membership (read : pathRoleStrings pool rs=.ok refs) (x : Nat×Nat) (hx : x ∈ rs) :
    refs.any (fun y => y.1==x.1)=pathStringTag x.1 := by
  have h := stringTags pool rs read
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i,hi,hit⟩
    have mem : x.1 ∈ refs.toList.map Prod.fst := by
      exact List.mem_map.mpr ⟨refs[i],by simp,beq_iff_eq.mp hit⟩
    rw [h] at mem
    obtain ⟨y,_,yy⟩ := List.mem_filterMap.mp mem
    split at yy <;> try contradiction
    next a => exact (Option.some.inj yy) ▸ a
  · intro yes
    have mem : x.1 ∈ refs.toList.map Prod.fst := by
      rw [h]; exact List.mem_filterMap.mpr ⟨x,by simpa using hx,by simp [yes]⟩
    obtain ⟨y,hy,yy⟩ := List.mem_map.mp mem
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp (by simpa using hy : y∈refs)
    exact ⟨i,hi,beq_iff_eq.mpr (eq ▸ yy)⟩

def scalar (row : Nat×Nat) := (row.1, if [3,4,6,7,12,13,17,23,25,26,32,34,36,
    0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains row.1 then 0 else row.2)
def visible (r : Pair) := r.1.filterMap fun x =>
  if [5,10].contains x.1 || r.2.any (fun y => y.1==x.1) then none else some (scalar x)
def cell (x : Nat×Nat) :=
  if [5,10].contains x.1 || pathStringTag x.1 then none else some (scalar x)

theorem canonical (read : pathRoleStrings pool rs=.ok refs) :
    visible (rs,refs)=rs.filterMap cell := by
  unfold visible cell
  rw [←Array.toList_inj]
  simp only [Array.toList_filterMap]
  have congrMem {α β : Type} {l : List α} {f g : α → Option β} (eq : ∀ x ∈ l, f x=g x) :
      l.filterMap f=l.filterMap g := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.filterMap_cons,eq x (by simp),ih (fun y h => eq y (by simp [h]))]
  apply congrMem
  intro x hx
  rw [membership read x (by simpa using hx)]

theorem patched (rs : Rows) (addr sz off : Nat) :
    (patchRows rs addr sz off).filterMap cell=rs.filterMap cell := by
  unfold patchRows
  rw [Array.filterMap_push_none (show cell (29,off)=none by rfl) (by simp),Array.filterMap_filterMap]
  congr 1
  funext ⟨t,v⟩
  by_cases a : t=15 <;> by_cases b : t=29 <;> by_cases c : t=5 <;> by_cases d : t=10 <;>
    simp_all [cell,pathTag,pathStringTag,Option.bind]

def morph (f : α → β) (k : Array α × List (Nat × List α)) :=
  (k.1.map f,k.2.map fun w => (w.1,w.2.map f))

theorem numeric (s : PathNameSource) : policies s=morph visible (shape s) := by
  simp only [morph,shape,Array.map_map,List.map_map,Function.comp_def]
  rfl

theorem mapped (f : Pair → β) (v : View) (ws : EarlierRoot.Worlds) (k : Pair) :
    morph f (expected v ws k) =
    (Array.replicate (linkedCount v) (f k),ws.map fun w => (w.1,List.replicate w.2.length (f k))) := by
  simp [expected,morph,List.map_map,Function.comp_def]

def defRow (rs : Rows) := rs.any (fun x => verdefTag x.1)

theorem noDefs_patch (old : defRow rs=false) : defRow (patchRows rs addr sz off)=false := by
  simp only [defRow,Array.any_eq_false'] at old ⊢
  intro x hx
  rcases Array.mem_push.mp hx with mem|rfl
  · obtain ⟨p,hp,found⟩ := Array.mem_filterMap.mp mem
    split at found <;> try contradiction
    cases found; exact old p hp
  · exact of_decide_eq_true rfl

theorem noDefs_roles (sh : shape t=expected v ws (rs,refs)) (absent : defRow rs=false)
    (sec : t.view.sections.any (·.kind == 0x6ffffffd)=false) : appendNoDefs t=true := by
  have each : ∀ a ∈ t.linked.toList ++ t.worlds.flatMap Prod.snd, defRow a.rows=false := by
    intro a ha
    rcases List.mem_append.mp ha with linked|world
    · have m : key a ∈ (shape t).1 := Array.mem_map.mpr ⟨a,by simpa using linked,rfl⟩
      rw [sh] at m
      have eq := (Array.mem_replicate.mp m).2
      exact (congrArg (fun k : Pair => defRow k.1) eq).trans absent
    · obtain ⟨w,hw,ar⟩ := List.mem_flatMap.mp world
      have m : (w.1,w.2.map key) ∈ (shape t).2 := List.mem_map.mpr ⟨w,hw,rfl⟩
      rw [sh] at m
      obtain ⟨z,_,eq⟩ := List.mem_map.mp m
      have item : key a ∈ w.2.map key := List.mem_map.mpr ⟨a,ar,rfl⟩
      rw [← show List.replicate z.2.length (rs,refs)=w.2.map key from congrArg Prod.snd eq] at item
      exact (congrArg (fun k : Pair => defRow k.1) (List.mem_replicate.mp item).2).trans absent
  have stop : (t.linked.toList ++ t.worlds.flatMap Prod.snd).any (fun r => defRow r.rows)=false :=
    List.any_eq_false.mpr (fun a h => by simp [each a h])
  change (!t.view.sections.any (·.kind == 0x6ffffffd) && !(t.linked.toList ++ t.worlds.flatMap Prod.snd).any (fun r => defRow r.rows)) = true
  simp [sec,stop]
end CoupledPolicy
