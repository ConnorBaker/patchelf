import UniformNotes
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.UniformNotes
abbrev Labels := Array (Option RuntimeNoteArea)
private def label : List RuntimeNoteArea → Labels → Option Labels
  | [], acc => some acc
  | a::as, acc => if acc[a.segment]? == some none then label as (acc.set! a.segment (some a)) else none

def numbered (count : Nat) (areas : List RuntimeNoteArea) : Bool :=
  decide (((label areas (Array.replicate count none)).map (fun z => z.toList.filterMap id)) = some areas)

private abbrev Values := Array (Option (List NoteMeaning))
private def step (src : ByteArray) (f : Format) (a : RuntimeNoteArea) (s : Values) :
    Except String (ForInStep Values) := do
  let notes ← a.meanings f src
  if let some previous := s[a.segment]! then
    need (previous == notes) "retained NOTE meanings depend on the loader page size"
  return .yield (s.set! a.segment (some notes))

private theorem place (as : List RuntimeNoteArea) (acc final : Labels) (values : RuntimeNoteArea → List NoteMeaning)
    (layout : label as acc = some final) (read : ∀ a ∈ as, a.meanings f src = .ok (values a)) :
    forIn as (acc.map (Option.map values)) (step src f) = .ok (final.map (Option.map values)) := by
  induction as generalizing acc with
  | nil => cases layout; rfl
  | cons a as ih =>
    simp only [label] at layout
    split at layout
    next h =>
      have empty : acc[a.segment]? = some none := by
        cases e : acc[a.segment]? with
        | none => simp [e] at h
        | some x => cases x <;> simp_all
      have valid : a.segment < acc.size := by
        by_cases inside : a.segment < acc.size
        · exact inside
        · simp [inside] at empty
      have raw : acc[a.segment] = none := by simpa [valid] using empty
      have live : a.segment < (acc.map (Option.map values)).size := by simpa using valid
      rw [List.forIn_cons]
      simp only [step,read a (by simp),bind,Except.bind,getElem!_pos (acc.map (Option.map values)) a.segment live,Array.getElem_map,raw,
        Option.map_none,pure,Except.pure]
      have z := ih _ layout (fun a h => read a (by simp [h]))
      simpa [Array.set!] using z
    next => contradiction

private theorem decoded (as : List α) (f : α → Except String β) (deflt : β) (old : as.mapM f = .ok vals) :
    vals = as.map (fun a => (f a).toOption.getD deflt) ∧
    ∀ a ∈ as, f a = .ok ((f a).toOption.getD deflt) := by
  induction as generalizing vals with
  | nil => cases old; simp
  | cons a as ih =>
    rw [List.mapM_cons] at old
    cases e : f a with
    | error msg => simp [e,bind,Except.bind] at old
    | ok b =>
      cases et : as.mapM f with
      | error msg => simp [e,et,bind,Except.bind] at old
      | ok bs =>
        obtain ⟨rfl,all⟩ := ih et
        simp [e,et,bind,Except.bind,pure,Except.pure] at old
        subst vals
        constructor
        · simp [e,Except.toOption]
        · intro x hx; rcases List.mem_cons.mp hx with rfl|hi
          · simp [e,Except.toOption]
          · exact all _ hi

def keptRow (r : List NoteMeaning) : Option (List NoteMeaning) :=
  let rest := r.filter (fun (k,n,_) => !(k == nixCacheNoteType.toNat && n == nixCacheOwner))
  if rest.isEmpty then none else some rest

private theorem collapse (xs : List (Option RuntimeNoteArea)) (val : RuntimeNoteArea → List NoteMeaning) :
    (xs.map (fun x => ((x.map val).getD []))).filterMap keptRow =
      ((xs.filterMap id).map val).filterMap keptRow := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simpa [show keptRow [] = none from rfl] using ih
    | some a => cases e : keptRow (val a) <;> simp [e,ih]

theorem common_read (seen : view src = .ok v)
    (shape : runtimeNoteAreas v src.size (fun i => v.format.field src v.format.program (v.phBase i)) = .ok areas)
    (order : numbered v.segments.size areas = true)
    (reading : areas.mapM (·.meanings v.format src) = .ok rows) :
    retainedNotes src = .ok (rows.filterMap keptRow) := by
  simp only [numbered,decide_eq_true_eq] at order
  cases l : label areas (Array.replicate v.segments.size none) with
  | none => simp [l] at order
  | some final =>
    simp [l] at order
    obtain ⟨rfl,reads⟩ := decoded _ _ [] reading
    let val := fun a : RuntimeNoteArea => (a.meanings v.format src).toOption.getD []
    have filled := place areas _ final val l reads
    simp at filled
    have got : v.noteMeanings src = .ok ((final.map (Option.map val)).map (fun (x : Option (List NoteMeaning)) => x.getD [])) := by
      change (do let as ← runtimeNoteAreas v src.size (fun i => v.format.field src v.format.program (v.phBase i))
                 let b : Values ← forIn as (Array.replicate v.segments.size none) (step src v.format)
                 return b.map (fun (x : Option (List NoteMeaning)) => x.getD [])) = _
      rw [shape]
      simp [bind,Except.bind,filled,pure,Except.pure]
    unfold retainedNotes
    rw [seen]
    simp only [bind,Except.bind,got,pure,Except.pure,Except.ok.injEq]
    change (((final.map (Option.map val)).map (fun (x : Option (List NoteMeaning)) => x.getD [])).toList.filterMap keptRow) = _
    simp only [Array.toList_map,List.map_map,Function.comp_def]
    rw [collapse,order]

private theorem visit_member (xs : List α) {f : α → Except String β}
    (h : xs.mapM f = .ok y) (hx : x ∈ xs) : ∃ z, f x = .ok z := by
  induction xs generalizing y with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases e : f a with
    | error msg => simp [e,bind,Except.bind] at h
    | ok b =>
      cases et : as.mapM f with
      | error msg => simp [e,et,bind,Except.bind] at h
      | ok bs =>
        rcases List.mem_cons.mp hx with rfl|hi
        · exact ⟨_,e⟩
        · exact ih et hi

private theorem bind_before {a : Except String α} {f : α → Except String β}
    (h : a.bind f = .ok y) : ∃ b, a = .ok b ∧ f b = .ok y := by
  cases a <;> simp_all [Except.bind]

private theorem role_decode (seen : view src = .ok v)
    (g : Geometry v src.size (raw v src v.pht.pos) areas)
    (hw : w ∈ g.worlds) (ho : o ∈ w.2.2) (pass : roleNotes src = .ok obs) :
    ∃ rs, areas.mapM (·.meanings v.format src) = .ok rs := by
  unfold roleNotes visitNoteRoles at pass
  rw [seen] at pass
  simp only [bind,Except.bind] at pass
  change (do let _ ← phtWorlds v (raw v src v.pht.pos) .both; _) = _ at pass
  rw [g.elected] at pass
  simp only [bind,Except.bind] at pass
  obtain ⟨_,wread⟩ := visit_member _ pass hw
  obtain ⟨_,oreads,_⟩ := bind_before wread
  obtain ⟨_,oread⟩ := visit_member _ oreads ho
  rw [g.canonical _ hw _ ho] at oread
  simp only [need,g.bound,if_true,pure,Except.pure] at oread
  change (do let _ ← noteAreasIn v src.size (raw v src v.pht.pos) [w.2.1]; _) = _ at oread
  rw [g.areasAt w hw] at oread
  simp only [bind,Except.bind] at oread
  obtain ⟨rs,h,_⟩ := bind_before oread
  exact ⟨_,h⟩

def firstRole (obs : RoleNotes) : Option RetainedNotes := obs.head?.bind fun w => w.2.head?

private theorem first_groups {g : Geometry v size p areas} (first : g.worlds = w :: ws) (someOrigin : w.2.2 = o :: os) :
    firstRole (groups (sig g.worlds) rows) = some rows := by
  rcases w with ⟨page,layers,origins⟩
  simp only at someOrigin
  simp [firstRole,groups,sig,first,someOrigin,List.replicate_succ]

theorem from_roles (seen : view src = .ok v)
    (g : Geometry v src.size (raw v src v.pht.pos) areas)
    (first : g.worlds = w :: ws) (someOrigin : w.2.2 = o :: os)
    (shape : runtimeNoteAreas v src.size (raw v src v.pht.pos) = .ok areas)
    (order : numbered v.segments.size areas = true)
    (pass : roleNotes src = .ok obs) :
    (some <$> retainedNotes src) = .ok ((firstRole obs).map (List.filterMap keptRow)) := by
  obtain ⟨rs,decode⟩ := role_decode seen g (w := w) (o := o) (by simp [first]) (by simp [someOrigin]) pass
  have roles := role_read seen g decode
  rw [pass] at roles
  rw [Except.ok.inj roles, first_groups (g := g) first someOrigin,
    common_read seen shape order decode]
  change Except.ok (some (rs.filterMap keptRow)) = (Except.ok (some ((rs.filter (!·.isEmpty)).filterMap keptRow)) : Except String _)
  rw [Except.ok.injEq,Option.some.injEq]
  clear decode roles
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r with
    | nil => simp [show keptRow [] = none from rfl,ih]
    | cons a as => cases h : keptRow (a::as) <;> simp [h,ih]
#print axioms from_roles
end Patchelf.Research.UniformNotes
