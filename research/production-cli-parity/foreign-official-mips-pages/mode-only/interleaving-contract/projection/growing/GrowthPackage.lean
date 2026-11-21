import RoleProjection
import PublicFile
import OriginalFinish
open Patchelf Elf ClassView Fields Fields.Columns PathProjection
namespace Patchelf.Research.Growth

private theorem countedRefs (xs : List α) (read : α → Except String (Option β)) (p : α → Bool) (q : β → Bool)
    (hit : ∀ x o, read x=.ok o → (o.map q).getD false=p x)
    (done_ : xs.filterMapM read=.ok ys) : ys.countP q=xs.countP p := by
  induction xs generalizing ys with
  | nil => cases done_; rfl
  | cons x xs ih =>
    rw [List.filterMapM_cons] at done_
    cases g : read x with
    | error e => rw [g] at done_; cases done_
    | ok o =>
      have val := hit x o g
      cases h : xs.filterMapM read <;> cases o <;>
        simp only [g,bind,Except.bind,h,pure,Except.pure] at done_ <;> cases done_ <;>
        simp_all [List.countP_cons]

private theorem refCount (xs : Array Row) (pool : ByteArray) (read : refStrings pool xs=.ok refs) :
    (paths refs).size = xs.toList.countP (fun r => pathTag r.1) := by
  let f := fun (r : Row) => if stringRefTag r.1 then some <$> readRef pool r else pure none
  have hit (r : Row) (o : Option Ref) (h : f r=.ok o) : (o.map (fun y => pathTag y.1)).getD false=pathTag r.1 := by
    rcases r with ⟨k,ix⟩
    by_cases yes : stringRefTag k=true
    · cases look : (StringTable.mk pool).lookup ix with
      | none => simp [f,yes,readRef,look,Functor.map,Except.map] at h
      | some name =>
        simp [f,yes,readRef,look,Functor.map,Except.map,pure,Except.pure] at h
        cases h; rfl
    · have no : pathTag k=false := by
        simp only [stringRefTag,Bool.or_eq_true,beq_iff_eq] at yes
        simp_all [pathTag]
      simp only [f,yes,pure,Except.pure] at h
      cases h; exact no.symm
  rcases xs with ⟨ls⟩
  simp only [refStrings,List.filterMapM_toArray] at read
  change List.toArray <$> ls.filterMapM f = _ at read
  cases h : ls.filterMapM f with
  | error e => rw [h] at read; cases read
  | ok out =>
    rw [h] at read; cases read
    simpa [paths,List.countP_eq_length_filter] using countedRefs ls f _ _ hit h

private theorem selectedCount (rows : Array Row) (str : StringTable) (sel : replacementRow rows str none raw=.ok i) :
    rows.toList.countP (fun r => pathTag r.1)=1 := by
  let pred := fun (r : Row) => pathTag r.1
  let step := fun (r : Row × Nat) => if pred r.1 then some r.2 else none
  have single : (rows.zipIdx.filterMap step)=#[i] := by
    cases u : uniqueIndex rows pred "active search path" with
    | error e =>
      change replacementRow rows str none raw=.ok i at sel
      simp [replacementRow,stringRow,show (fun (r : Row) => r.1==15 || r.1==29)=pred from rfl,u] at sel
    | ok k =>
      have ki : k=i := by simpa [replacementRow,stringRow,show (fun (r : Row) => r.1==15 || r.1==29)=pred from rfl,u,pure,Except.pure] using sel
      subst k
      unfold uniqueIndex at u
      change uniqueIndex.match_3 (fun _ => Except String Nat) (rows.zipIdx.filterMap step) pure
        (fun _ => throw "expected one active search path")=.ok i at u
      generalize rows.zipIdx.filterMap step=ns at u ⊢
      rcases ns with ⟨ls⟩
      cases ls with
      | nil => cases u
      | cons a rest =>
        cases rest with
        | nil => cases u; rfl
        | cons b rest => cases u
  have size := congrArg (fun a : Array Nat => a.toList.length) single
  have stepPred : (fun x => (step x).isSome)=pred ∘ Prod.fst := by
    funext x; dsimp [step]; split <;> simp_all
  simpa only [Array.toList_filterMap,Array.toList_zipIdx,List.length_filterMap_eq_countP,stepPred,
    ← List.countP_map,List.zipIdx_map_fst,List.length_cons,List.length_nil] using size

private theorem singleton (x : Ready src raw page force) : ∃ k b, paths x.early.refs=#[(k,b)] := by
  have kind : x.early.dyn.kind≠8 := by
    intro eight
    have old := x.early.strings
    simp only [View.dynamicStrings,x.early.hd,eight,beq_self_eq_true,ite_true,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at old
    have hp := x.early.present
    rw [←old] at hp
    simp at hp
  have named := oldRefs x.o.v src x.early.dyn x.early.pool x.early.hd x.early.hp kind x.early.hr x.early.strings
  have only := (refCount _ _ named).trans (selectedCount _ _ x.early.hi)
  obtain ⟨⟨k,b⟩,h⟩ := List.length_eq_one_iff.mp (show (paths x.early.refs).toList.length=1 from only)
  exact ⟨k,b,Array.toList_inj.mp h⟩

abbrev namedStrings (bs : ByteArray) := do (← view bs).dynamicStrings bs
abbrev directStrings (bs : ByteArray) := do runtimeStrings (← view bs) bs

/-- The public setter's own result, observed by the named reader and the direct PT_DYNAMIC reader. -/
theorem package (q : Qualified src raw page force) :
    let out := (realize q).val
    let req := some (if force then 15 else 29,raw)
    setClassPath src raw force none page false=.ok out ∧
    (do let old ← namedStrings src
        let named ← namedStrings out
        let direct ← directStrings out
        checkPathRoleRequest [old,old] [named,direct] req [])=.ok () := by
  let out := realize q
  obtain ⟨_,setter,_,named,direct,_⟩ := out.property
  refine ⟨setter,?_⟩
  have old : namedStrings src=.ok q.early.refs := by
    unfold namedStrings; rw [q.original]; exact q.early.strings
  change namedStrings out.val=.ok _ at named
  change directStrings out.val=.ok _ at direct
  change (do let a ← namedStrings src; let b ← namedStrings out.val; let c ← directStrings out.val
             checkPathRoleRequest [a,a] [b,c] (some (if force then 15 else 29,raw)) [])=.ok ()
  rw [old,named,direct]
  apply strict_implies_checker (tag:=if force then 15 else 29) [q.early.refs,q.early.refs] (by cases force <;> rfl) (some (visibleText raw)) raw
  intro xs member
  have eq : xs=q.early.refs := by simpa using member
  subst xs
  obtain ⟨k,b,h⟩ := singleton q.toReady
  exact ⟨k,b,h,rfl⟩
/-- The direct source reader is independently elected; only its nonpaths and one readable
    active path are required. Its path text, mode and interleaving may differ. -/
theorem fromDirect (q : Qualified src raw page force) (h : directStrings src=.ok orig)
    (keeps : kept orig=kept q.early.refs) (single : (paths orig).size=1) :
    (do let old ← directStrings src
        let new_ ← directStrings (realize q).val
        checkPathRoleRequest [old] [new_] (some (if force then 15 else 29,raw)) [])=.ok () := by
  obtain ⟨_,_,_,_,fresh,_⟩ := (realize q).property
  change directStrings (realize q).val=.ok _ at fresh
  obtain ⟨k,b,one⟩ := singleton q.toReady
  have action := project q.early.refs (tag:=if force then 15 else 29) (by cases force <;> rfl) one (some (visibleText raw))
  rw [h,fresh]
  apply weak (by rfl)
  intro pair hp
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mem_singleton] at hp
  subst pair
  exact ⟨action.1.trans keeps.symm,action.2,by simp [Array.isEmpty,single]⟩
end Patchelf.Research.Growth
