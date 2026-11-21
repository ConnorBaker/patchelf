import SelectedObservers
import NineRows
open Patchelf Elf ClassView Fields Fields.Columns MappedRequirements
set_option linter.unusedSimpArgs false
namespace Fields.VersionGrowth
abbrev Request := Option (Nat × ByteArray)
def intended (request : Request) (rs : PathStrings) := match request with
  | none => rs
  | some (k,text) => rs.map (requestName k text)
def readNames (request : Request) (pool : ByteArray) (rs : Array Row) := do
  let names ← pathRoleStrings pool rs
  return intended request names

/-- A mapped role carries the same DYNAMIC and pool that its successful acquisition read. -/
theorem roleFields (hd : v.mappedDynamic b layers org=.ok (base,rows))
    (hp : v.mappedPool b layers rows=.ok (va,pool)) (h : readRole v b layers org=.ok r) :
    r.dynamic.2=rows ∧ r.pool.2=pool := by
  unfold readRole at h
  simp only [hd,hp,bind,Except.bind] at h
  repeat (split at h <;> first | contradiction | skip)
  cases h; exact ⟨rfl,rfl⟩

private theorem map_ok (xs : List α) (f : α → Except String β) (g : α → Except String γ)
    (act : β → γ) (read : xs.mapM f=.ok ys)
    (step : ∀ a∈xs, ∀ x, f a=.ok x → g a=.ok (act x)) :
    xs.mapM g=.ok (ys.map act) := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at read ⊢
    cases h : f a with
    | error e => rw [h] at read; cases read
    | ok x =>
      cases t : xs.mapM f with
      | error e => simp [h,t,bind,Except.bind] at read
      | ok tail =>
        simp only [h,t,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at read
        rw [←read,step a (by simp) x h,ih t (fun z hz => step z (by simp [hz]))]; rfl

private theorem each_ok (xs : List α) (f : α → Except String β) (h : xs.mapM f=.ok ys)
    (mem : y∈ys) : ∃ a∈xs, f a=.ok y := by
  induction xs generalizing ys with
  | nil => cases h; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    cases first : f a with
    | error e => rw [first] at h; cases h
    | ok v =>
      cases tail : xs.mapM f with
      | error e => simp [first,tail,bind,Except.bind] at h
      | ok vs =>
        simp only [first,tail,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
        rw [←h,List.mem_cons] at mem
        rcases mem with rfl|inside
        · exact ⟨a,by simp,first⟩
        · obtain ⟨b,hb,e⟩ := ih tail inside
          exact ⟨b,by simp [hb],e⟩

abbrev OldRoleNames := Array (Nat × ByteArray)
def recolor (n : PathStrings) (x : Nat × List OldRoleNames × α) :=
  (x.1,x.2.1.map (fun _ => n),x.2.2)
def withNames (n : PathStrings) (x : α × List (Nat × List OldRoleNames × β) × γ) :=
  (x.1,x.2.1.map (recolor n),(n,x.2.2))

/-- Upgrade the prior successful version grouping. Sizes, order, page labels,
    error behavior of the original capture and version metadata are retained. -/
theorem uniform (b : ByteArray) (v : View) (request : Request) (names : PathStrings)
    (hv : view b=.ok v) (hw : SelectedOuter.priorWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both=.ok ws)
    (before : SelectedOuter.priorversions b=.ok value)
    (every : ∀ w∈ws, ∀ o∈w.2.2, ∀ r, readRole v b w.2.1 o=.ok r → readNames request r.pool.2 r.dynamic.2=.ok names)
    (linked : ∀ d st, v.section b ".dynamic"=.ok d → v.section b ".dynstr"=.ok st →
      (do readNames request (st.file.bytes b) (← v.format.rows b d.file))=.ok names) :
    mipsGrowthVersions b request=.ok (withNames names value) := by
  let oldW := fun (w : Nat × List LoadPages × List Nat) => (do
    let roles ← w.2.2.mapM (readRole v b w.2.1)
    return (w.1,roles.map (fun r => r.strings.filter (fun t => !pathTag t.1)),rolesMeaning v.format roles []) : Except String _)
  let newW := fun (w : Nat × List LoadPages × List Nat) => (do
    let roles ← w.2.2.mapM (readRole v b w.2.1)
    let ns ← roles.mapM (fun r => readNames request r.pool.2 r.dynamic.2)
    return (w.1,ns,rolesMeaning v.format roles []) : Except String _)
  have step (w) (mem : w∈ws) (a) (rd : oldW w=.ok a) : newW w=.ok (recolor names a) := by
    cases h : w.2.2.mapM (readRole v b w.2.1) with
    | error e => simp [oldW,h,bind,Except.bind] at rd
    | ok roles =>
      have ok : roles.mapM (fun r => readNames request r.pool.2 r.dynamic.2)=.ok (roles.map fun _ => names) := by
        have point (r) (hr : r∈roles) : readNames request r.pool.2 r.dynamic.2=.ok names := by
          obtain ⟨o,ho,atRole⟩ := each_ok _ _ h hr
          exact every w mem o ho r atRole
        clear h rd
        induction roles with
        | nil => rfl
        | cons head tail ih =>
          rw [List.mapM_cons,point head (by simp),ih (fun r hr => point r (by simp [hr]))]; rfl
      simp only [oldW,h,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at rd
      rw [←rd]
      simp [newW,h,ok,recolor,bind,Except.bind,pure,Except.pure,Function.comp_def]
  unfold SelectedOuter.priorversions at before
  simp only [hv,hw,bind,Except.bind] at before
  cases ds : PathVersionNeeds.sections b v with
  | error e => rw [ds] at before; cases before
  | ok fields =>
    rw [ds] at before
    change (do let vs ← ws.mapM oldW; let tail ← mipsPathResidual v b (← v.section b ".dynamic") (← v.section b ".dynstr"); pure (fields,vs,tail))=_ at before
    cases hs : ws.mapM oldW with
    | error e => rw [hs] at before; cases before
    | ok vs =>
      have ns := map_ok ws oldW newW (recolor names) hs step
      cases hd : v.section b ".dynamic" <;> cases ht : v.section b ".dynstr" <;>
        simp only [hs,hd,ht,bind,Except.bind] at before <;> try contradiction
      rename_i dyn st
      cases tail : mipsPathResidual v b dyn st with
      | error e => rw [tail] at before; cases before
      | ok res =>
        rw [tail] at before; cases before
        have l := linked dyn st hd ht
        cases hr : v.format.rows b dyn.file with
        | error e => rw [hr] at l; cases l
        | ok rows =>
          rw [hr] at l
          change readNames request (st.file.bytes b) rows=.ok names at l
          cases pv : pathRoleStrings (st.file.bytes b) rows with
          | error e => simp [readNames,pv,bind,Except.bind] at l
          | ok r =>
            simp only [readNames,pv,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at l
            have okBind {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f)=f x := rfl
            simp only [mipsGrowthVersions,mipsVersionRead,View.worldValues,Id.run,Id.instMonad,
              bind_assoc,pure_bind,hv,okBind,ds,SelectedOuter.worlds_both,hw,hd,ht,hr,pv,tail] 
            change (do let vs ← ws.mapM newW; pure (fields,vs,intended request r,res))=_
            rw [ns,l]; rfl
end Fields.VersionGrowth
