import LinkedRoles
open Patchelf.Elf Patchelf.Elf.ClassView
namespace ChangedRole
structure KindAmounts (xs : Array ClassView.Section) (dyn sy : ClassView.Section) : Prop where
  selection : let matched := xs.toList.filter (fun s => s.kind == 6 || s.kind == 11)
              matched = [dyn,sy] ∨ matched = [sy,dyn]

private def tally (role : PathNameRole) (names : Array (Option ByteArray)) (st : Names)
    (s : ClassView.Section) : Names :=
  ⟨if s.kind == 6 then st.1.push role else st.1,if s.kind == 11 then st.2.push names else st.2⟩

private theorem filterTallies (role : PathNameRole) (names : Array (Option ByteArray)) (xs : List ClassView.Section)
    (st : Names) : xs.foldl (tally role names) st =
        (xs.filter (fun s => s.kind == 6 || s.kind == 11)).foldl (tally role names) st := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    by_cases p : x.kind = 6 ∨ x.kind = 11
    · simpa [p] using ih (tally role names st x)
    · have p6 : x.kind ≠ 6 := fun eq => p (.inl eq)
      have p11 : x.kind ≠ 11 := fun eq => p (.inr eq)
      simpa [p6,p11,tally] using ih st

private theorem each (xs : List α) (f : β → α → Except String β) (g : β → α → β)
    (steps : ∀ x ∈ xs, ∀ st, f st x = .ok (g st x)) (st : β) :
    xs.foldlM f st = .ok (xs.foldl g st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldlM_cons,List.foldl_cons,steps a (by simp) st,Bind.bind,Except.bind]
    exact ih (fun x hx => steps x (by simp [hx])) (g st a)

theorem pairRead (f : Format) (b : ByteArray) (v : View) (dyn pool sy : ClassView.Section)
    (rs : Array Row) (refs : PathStrings) (ns : Array (Option ByteArray))
    (only : KindAmounts v.sections dyn sy)
    (dk : dyn.kind = 6) (sk : sy.kind = 11) (link : v.sections[dyn.link]? = some pool)
    (same : sy.link = dyn.link) (pb : pool.file.within b.size = true)
    (db : dyn.file.within b.size = true) (sb : sy.file.within b.size = true)
    (wire : f.rows b ⟨dyn.file.pos,dyn.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok rs)
    (strings : pathRoleStrings (pool.file.bytes b) rs = .ok refs)
    (symbols : StoredRunpath.names f (sy.file.bytes b) (pool.file.bytes b) = .ok ns) :
    let role : PathNameRole := ⟨dyn.file,0,[],rs,pool.file.bytes b,#[],refs⟩
    v.sections.toList.foldlM (takeSection f v b) ⟨#[],#[]⟩ = .ok ⟨#[role],#[ns]⟩ := by
  intro role
  rw [each _ _ (tally role ns) ?_,filterTallies]
  · rcases only.selection with sel | sel <;> rw [sel] <;> simp [tally,dk,sk]
  · intro x mem st
    rcases st with ⟨rs,syms⟩
    have k (take : x.kind = 6 ∨ x.kind = 11) : x = dyn ∨ x = sy := by
      have member : x ∈ v.sections.toList.filter (fun s => s.kind == 6 || s.kind == 11) := by simp [mem,take]
      rcases only.selection with sel | sel <;> rw [sel] at member <;> simp_all [or_comm]
    by_cases hd : x.kind = 6
    · have eq := (k (.inl hd)).resolve_right (fun eq => by simp [eq,sk] at hd)
      subst x
      simp [takeSection,tally,dk,link,db,pb,need,wire,strings,role,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · by_cases hs : x.kind = 11
      · have eq := (k (.inr hs)).resolve_left (fun eq => by simp [eq,dk] at hs)
        subst x
        simp [takeSection,tally,sk,same,link,sb,pb,need,symbols,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp [takeSection,tally,hd,hs,Pure.pure,Except.pure]
end ChangedRole
