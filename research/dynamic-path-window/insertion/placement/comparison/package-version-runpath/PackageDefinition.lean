import VersionChainFrame
namespace ElfDenotation.PackageDefinition
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat Versions PackageVersions
open SelectedVersionDefinitions

abbrev capture := SelectedVersionDefinitions.decode
def meaning (rows : List Definition) := rows.map SelectedVersionDefinitions.meaning
def auxSpans (pool : Window) (a : Auxiliary) : List Range :=
  [(a.coordinate,8),(pool.offset+a.residual.1.val,a.text.val.length+1)]
def defSpans (pool : Window) (row : Definition) : List Range :=
  (row.coordinate,20) :: row.auxiliaries.flatMap (auxSpans pool)
def permits (pool : Window) (rows : List Definition) := clear (rows.flatMap (defSpans pool))

private theorem aux_frame {s t : Buffer} {order : ByteOrder} {pool : Window} {p r : Nat}
    {a : Auxiliary} {n : Nat} (hit : SelectedVersionDefinitions.auxStep s order pool p r = .ok (a,n))
    (grow : s.size ≤ t.size)
    (bytes : ∀ span ∈ auxSpans pool a, VersionWindowReplay.BytesAgree s t span.1 span.2) :
    SelectedVersionDefinitions.auxStep t order pool p r = .ok (a,n) := by
  unfold SelectedVersionDefinitions.auxStep at hit ⊢
  cases raw : SelectedVersionDefinitions.auxDecl.read s order p with
  | error e => simp [raw,Bind.bind,Except.bind] at hit
  | ok row =>
    cases name : RoleCore.readText s pool.offset pool.size row.1.val with
    | error e => simp [raw,name,Bind.bind,Except.bind] at hit
    | ok text =>
      simp [raw,name,Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
      obtain ⟨rfl,rfl⟩ := hit
      have rt := VersionWindowReplay.row_replay SelectedVersionDefinitions.auxDecl _ raw grow
        (bytes (p,8) (by simp [auxSpans])) (Nat.le_refl _) (show p+8 ≤ p+8 from Nat.le_refl _)
      have nt := text_frame (pool:=pool) name grow (bytes (pool.offset+row.1.val,text.val.length+1) (by simp [auxSpans]))
      simp [rt,nt,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem def_frame {s t : Buffer} {order : ByteOrder} {pool : Window} {p r : Nat}
    {a : Definition} {n : Nat} (hit : definitionStep s order pool p r = .ok (a,n))
    (grow : s.size ≤ t.size)
    (bytes : ∀ span ∈ defSpans pool a, VersionWindowReplay.BytesAgree s t span.1 span.2) :
    definitionStep t order pool p r = .ok (a,n) := by
  unfold definitionStep at hit ⊢
  cases raw : definitionDecl.read s order p with
  | error e => simp [raw,Bind.bind,Except.bind] at hit
  | ok row =>
    let first := row.2.2.2.2.2.1.val
    by_cases good : (decide (0 < first) && decide (first < r)) = true
    · cases aux : SharedRelativeChain.walk 8 (SelectedVersionDefinitions.auxStep s order pool) (p+first) (r-first) with
      | error e =>
        simp only [raw,Bind.bind,Except.bind,←show first = row.2.2.2.2.2.1.val from rfl,good,require, ↓reduceIte,Pure.pure,Except.pure,aux,Bind.bind,Except.bind] at hit
        cases hit
      | ok children =>
        by_cases complete : (decide (0 < row.2.2.2.1.val) && children.length == row.2.2.2.1.val) = true
        · simp only [raw,Bind.bind,Except.bind,←show first = row.2.2.2.2.2.1.val from rfl,good,require, ↓reduceIte,Pure.pure,Except.pure,aux,complete, ↓reduceIte, Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
          simp only [Except.ok.injEq,Prod.mk.injEq] at hit
          obtain ⟨rfl,rfl⟩ := hit
          have rt := VersionWindowReplay.row_replay definitionDecl _ raw grow
            (bytes (p,20) (by simp [defSpans])) (Nat.le_refl _) (show p+20 ≤ p+20 from Nat.le_refl _)
          have atarget := walk_frame _ (SelectedVersionDefinitions.auxStep t order pool) aux (by
            intro _ _ x _ member seen
            apply aux_frame seen grow
            intro span hs
            exact bytes span (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,member,hs⟩)))
          simp only [rt,←show first = row.2.2.2.2.2.1.val from rfl,good,require, ↓reduceIte,Pure.pure,Except.pure,atarget,complete, ↓reduceIte, Bind.bind,Except.bind,Pure.pure,Except.pure]
        · simp only [raw,Bind.bind,Except.bind,←show first = row.2.2.2.2.2.1.val from rfl,good,require,↓reduceIte,Pure.pure,Except.pure,aux,ite_eq_right complete] at hit
          cases hit
    · simp only [raw,Bind.bind,Except.bind,←show first = row.2.2.2.2.2.1.val from rfl,require,
        ite_eq_right good] at hit
      cases hit

theorem replay {s t : Buffer} {order : ByteOrder} {pool area : Window} {count : Nat}
    {rows : List Definition} {writes : List Range} (hit : capture s order pool area count = .ok rows)
    (safe : permits pool rows writes = true) (grow : s.size ≤ t.size)
    (frame : ∀ i, (∀ w ∈ writes, i < w.1 ∨ w.1+w.2 ≤ i) → t.byte i = s.byte i) :
    capture t order pool area count = .ok rows := by
  unfold capture SelectedVersionDefinitions.decode at hit ⊢
  cases raw : SharedRelativeChain.walk 20 (definitionStep s order pool) area.offset area.size with
  | error e => simp [raw,Bind.bind,Except.bind] at hit
  | ok xs =>
    by_cases good : (decide (0<count) && xs.length == count) = true
    · simp [raw,good,require, ↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
      subst rows
      have target := walk_frame _ (definitionStep t order pool) raw (by
        intro _ _ x _ member seen
        apply def_frame seen grow
        intro span listed
        exact cleared safe (List.mem_flatMap.mpr ⟨x,member,listed⟩) frame)
      simp [target,good,require, ↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · simp [raw,good,require, ↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind] at hit
end ElfDenotation.PackageDefinition
