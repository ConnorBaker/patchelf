import EagerVersionCells
namespace ElfDenotation.EagerVersym
open Growth TypedRelocations RuntimeRoles

/-- The exact halfword schedule of the eager projection, checked on the source. -/
def permits (v : View src) (writes : List (Nat × Nat)) : Bool :=
  match queries v with
  | .error _ => false
  | .ok none => true
  | .ok (some (base,main,plt)) => (main ++ plt).all (fun r => cellClear v base r writes)

private theorem readRows (v : View src) (v' : View dst) (order : v'.order=v.order)
    (programs : v'.programs=v.programs) (frame : SymbolRunpathChoice.Framed src dst writes)
    (rows : List (Row .rela)) (checked : ∀ r ∈ rows, cellClear v base r writes = true) :
    ∃ values, rows.mapM (versionAt v base) = .ok values ∧
      rows.mapM (versionAt v' base) = .ok values := by
  induction rows with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons r rs ih =>
    have good := checked r (by simp)
    obtain ⟨val,read⟩ := versionAt_success v good
    have next := (versionAt_frame v v' order programs good frame).trans read
    obtain ⟨vs,hs,ht⟩ := ih (fun x hx => checked x (by simp [hx]))
    exact ⟨val::vs,by simp [List.mapM_cons,read,hs,Bind.bind,Except.bind,Pure.pure,Except.pure],by simp [List.mapM_cons,next,ht,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem observeView_frame (v : View src) (v' : View dst) (order : v'.order=v.order)
    (programs : v'.programs=v.programs) (scheduleEq : queries v'=queries v)
    (checked : permits v writes = true) (frame : SymbolRunpathChoice.Framed src dst writes) :
    ∃ val, observeView v = .ok val ∧ observeView v' = .ok val := by
  cases q : queries v with
  | error err => simp [permits,q] at checked
  | ok query =>
    cases query with
    | none => exact ⟨none,by simp [observeView,q,Bind.bind,Except.bind,Pure.pure,Except.pure],by simp [observeView,scheduleEq,q,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
    | some query =>
      obtain ⟨base,ms,ps⟩ := query
      simp only [permits,q,List.all_eq_true] at checked
      obtain ⟨m,hm,hm'⟩ := readRows v v' order programs frame ms
        (fun r hr => checked r (List.mem_append_left _ hr))
      obtain ⟨p,hp,hp'⟩ := readRows v v' order programs frame ps
        (fun r hr => checked r (List.mem_append_right _ hr))
      exact ⟨some (m,p),by simp [observeView,q,hm,hp,Bind.bind,Except.bind,Pure.pure,Except.pure],by simp [observeView,scheduleEq,q,hm',hp',Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
end ElfDenotation.EagerVersym
