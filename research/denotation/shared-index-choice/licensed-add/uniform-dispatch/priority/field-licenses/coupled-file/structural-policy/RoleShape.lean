import ObjectAcceptance
open Patchelf Elf ClassView FixedOrigin.GrowingNames
namespace CoupledPolicy
abbrev Pair := Rows × PathStrings
def key (r : PathNameRole) : Pair := (r.rows,r.strings)
def shape (s : PathNameSource) :=
  (s.linked.map key, s.worlds.map fun w => (w.1,w.2.map key))
def linkedCount (v : View) := (v.sections.toList.filter fun s => s.kind == 6).length
def expected (v : View) (ws : Worlds) (k : Pair) :=
  (Array.replicate (linkedCount v) k,ws.map fun (p,rs) => (p,List.replicate rs.length k))

private theorem foldSuccess {σ τ α : Type} (xs : List α) (step : α → σ → E (ForInStep σ))
    (proj : σ → τ) (update : τ → α → τ)
    (each : ∀ x ∈ xs, ∀ acc z, step x acc=.ok z →
      ∃ next, z=.yield next ∧ proj next=update (proj acc) x) :
    ∀ a b, forIn xs a step=.ok b → proj b=xs.foldl update (proj a) := by
  induction xs with
  | nil => intro a b h; cases h; rfl
  | cons x xs ih =>
    intro a b h
    rw [List.forIn_cons] at h
    cases head : step x a with
    | error e => simp [head,bind,Except.bind] at h
    | ok z =>
      obtain ⟨q,rfl,kept⟩ := each x (by simp) a z head
      simp only [head,bind,Except.bind] at h
      simpa only [List.foldl_cons,← kept] using ih (fun y h => each y (by simp [h])) q b h

private theorem bindOk {a : E α} {k : α → E β} (h : a >>= k=.ok z) :
    ∃ x, a=.ok x ∧ k x=.ok z := by cases a with | error => contradiction | ok x => exact ⟨x,rfl,h⟩

private theorem appendFold (xs : List α) (f : α → List β) (init : List β) :
    xs.foldl (fun a x => a ++ f x) init=init ++ xs.flatMap f := by
  induction xs generalizing init <;> simp_all [List.append_assoc]

abbrev TableSpan (f : Format) (s : ClassView.Section) : Span :=
  ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩
structure Common (v : View) (f : Format) (rd : Reads) (ws : Worlds)
    (rs : Rows) (pool : ByteArray) : Prop where
  hasDynamic : v.segments.any (·.kind == 2)=true
  pages : rd.worlds=.ok ws
  sectionRows : ∀ sec ∈ v.sections, sec.kind=6 → rd.rows (TableSpan f sec)=.ok rs
  sectionPool : ∀ sec ∈ v.sections, sec.kind=6 → ∀ p, v.sections[sec.link]?=some p →
    rd.slice p.file=.ok pool
  dynRows : ∀ w ∈ ws, ∀ a ∈ w.2, ∃ addr, rd.dynamic a.1 a.2=.ok (addr,rs)
  dynPool : ∀ w ∈ ws, ∀ a ∈ w.2, ∃ addr, rd.pool a.1 rs=.ok (addr,pool)

private theorem visitKept (effects : List α) (test : α → Bool) (k : Pair) :
    ∀ init, effects.foldl (fun (a : List Pair) x => a ++ (if test x then [k] else [])) init =
      init ++ List.replicate (effects.filter test).length k := by
  intro init
  rw [appendFold]
  congr 1
  induction effects with
  | nil => rfl
  | cons x xs ih => by_cases h : test x <;> simp [h,ih,List.replicate_succ]

private theorem okBind (x : α) (k : α → E β) : Except.ok x >>= k=k x := rfl

private theorem singles (xs : List α) (g : α → β) : xs.flatMap (fun x => [g x])=xs.map g := by
  induction xs <;> simp_all

theorem uniform {v f rd ws rs pool} (c : Common v f rd ws rs pool)
    (spell : pathRoleStrings pool rs=.ok refs)
    (acquired : core v f size rd=.ok (some t)) :
    t.view=v ∧ shape t=expected v ws (rs,refs) := by
  unfold core at acquired
  obtain ⟨sec,sections,acquired⟩ := bindOk acquired
  simp only [c.hasDynamic,↓reduceIte,c.pages,okBind,pure_bind] at acquired
  obtain ⟨worlds,worldRead,exit⟩ := bindOk acquired
  cases exit
  have linked : sec.1.toList.map key=List.replicate (linkedCount v) (rs,refs) := by
    rw [← Array.forIn_toList] at sections
    have h := foldSuccess v.sections.toList _ (fun (x : MProd (Array PathNameRole) DeclaredSymbolNames) => x.1.toList.map key)
      (fun a s => a ++ (if s.kind==6 then [(rs,refs)] else [])) (by
        intro x hx acc z step
        dsimp only at step ⊢
        by_cases dyn : x.kind=6
        · simp only [dyn,beq_self_eq_true,Bool.or_true,↓reduceIte] at step ⊢
          cases hpool : v.sections[x.link]? with
          | none => simp only [hpool] at step; contradiction
          | some p =>
            simp only [hpool] at step
            obtain ⟨_,_,step⟩ := bindOk step
            rw [c.sectionPool x (by simpa using hx) dyn p hpool] at step
            simp only [okBind,show (6 == 11)=false by decide,Bool.false_eq_true,↓reduceIte] at step
            rw [c.sectionRows x (by simpa using hx) dyn] at step
            simp only [okBind,spell,pure_bind] at step
            cases step
            exact ⟨_,rfl,by simp [key]⟩
        · by_cases sym : x.kind=11
          · simp only [sym,beq_self_eq_true,Bool.true_or,↓reduceIte] at step
            cases hpool : v.sections[x.link]? with
            | none => simp only [hpool] at step; contradiction
            | some p =>
              simp only [hpool] at step
              obtain ⟨_,_,step⟩ := bindOk step
              obtain ⟨_,_,step⟩ := bindOk step
              obtain ⟨_,_,step⟩ := bindOk step
              obtain ⟨_,_,step⟩ := bindOk step
              cases step; exact ⟨_,rfl,by simp [dyn]⟩
          · simp [sym,dyn] at step; cases step; exact ⟨_,rfl,by simp [dyn]⟩) _ _ sections
    exact h.trans (visitKept v.sections.toList (fun s => s.kind==6) (rs,refs) [])
  let wk := fun (x : Nat × List PathNameRole) => (x.1,x.2.map key)
  let out := fun (w : Nat × List (List LoadPages × Nat)) => (w.1,List.replicate w.2.length (rs,refs))
  have h := foldSuccess ws _ (List.map wk) (fun a w => a ++ [out w]) (by
    intro w hw acc z step
    obtain ⟨roles,inside,step⟩ := bindOk step
    cases step
    have rh := foldSuccess w.2 _ (List.map key) (fun a _ => a ++ [(rs,refs)]) (by
      intro o ho state z step
      obtain ⟨addr,ha⟩ := c.dynRows w hw o ho
      obtain ⟨poolVA,hp⟩ := c.dynPool w hw o ho
      rw [ha] at step
      simp only [okBind] at step
      obtain ⟨ext,_,step⟩ := bindOk step
      cases ext with
      | none => contradiction
      | some e =>
        simp only [hp,okBind] at step
        split at step
        · obtain ⟨_,_,step⟩ := bindOk step
          obtain ⟨_,_,step⟩ := bindOk step
          split at step
          next _ =>
            obtain ⟨_,_,step⟩ := bindOk step
            obtain ⟨_,_,step⟩ := bindOk step
            obtain ⟨_,_,step⟩ := bindOk step
            obtain ⟨_,_,step⟩ := bindOk step
            simp only [spell,okBind] at step
            cases step; exact ⟨_,rfl,by simp [key]⟩
          next _ =>
            obtain ⟨_,_,step⟩ := bindOk step
            obtain ⟨_,_,step⟩ := bindOk step
            simp only [spell,okBind] at step
            cases step; exact ⟨_,rfl,by simp [key]⟩
        · simp only [spell,okBind] at step
          cases step; exact ⟨_,rfl,by simp [key]⟩) _ _ inside
    have same : roles.map key=List.replicate w.2.length (rs,refs) := by
      rw [appendFold] at rh
      simpa [singles,List.map_const'] using rh
    exact ⟨_,rfl,by simp [wk,out,same]⟩) _ _ worldRead
  rw [appendFold] at h
  exact ⟨rfl,Prod.ext (by simpa only [shape,expected,← Array.toList_inj,Array.toList_map,Array.toList_replicate] using linked) (by simpa [shape,expected,wk,out,singles] using h)⟩
theorem stringTags (pool : ByteArray) (rs : Rows) (found : pathRoleStrings pool rs=.ok refs) :
    refs.toList.map Prod.fst = rs.toList.filterMap fun x => if pathStringTag x.1 then some x.1 else none := by
  unfold pathRoleStrings at found
  simp only [bind_pure,← Array.forIn_toList] at found
  have h := foldSuccess rs.toList _ (fun (acc : PathStrings) => acc.toList.map Prod.fst)
    (fun ks (x : Nat × Nat) => ks ++ (if pathStringTag x.1 then [x.1] else [])) (by
      intro x _ acc z read
      by_cases yes : pathStringTag x.1=true
      · simp only [yes,↓reduceIte] at read ⊢
        obtain ⟨_,_,read⟩ := bindOk read
        cases read; exact ⟨_,rfl,by simp⟩
      · simp only [yes] at read ⊢
        cases read; exact ⟨_,rfl,by simp⟩) _ _ found
  rw [appendFold] at h
  simp only [List.map_nil,List.nil_append] at h
  rw [h]
  induction rs.toList with
  | nil => rfl
  | cons a as ih => by_cases yes : pathStringTag a.1 <;> simp [yes,ih]

end CoupledPolicy
