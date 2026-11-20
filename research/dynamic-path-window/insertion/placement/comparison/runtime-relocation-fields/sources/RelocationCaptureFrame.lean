import RelocationPlan
import RelocationFrame
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeSymbolBindings TypedRelocations

theorem capture_from_input (hit : readInput file = .ok input)
    (roles : RuntimeRoles.discover file input.order input.programs input.rows = .ok (main,plt)) :
    RuntimeRoles.capture file = .ok
      ⟨input.order,input.header,input.programs,input.rows,main,plt,
       (input_stages hit).1,(input_stages hit).2.1,(input_stages hit).2.2,roles⟩ := by
  obtain ⟨hh,hp,hd⟩ := input_stages hit
  simp only [RuntimeRoles.capture,SharedLoadGeometry.attach_ok _ hh,
    Bind.bind,Except.bind,SharedLoadGeometry.attach_ok _ hp,
    SharedLoadGeometry.attach_ok _ hd,SharedLoadGeometry.attach_ok _ roles,
    Pure.pure,Except.pure]

theorem view_input (v : RuntimeRoles.View src) (hit : readInput src = .ok input) :
    ∃ (main : Option (RuntimeRoles.Range src input.order input.programs .main))
      (plt : Option (RuntimeRoles.Range src input.order input.programs .plt)),
      RuntimeRoles.discover src input.order input.programs input.rows = .ok (main,plt) ∧
      optionRows main = mainRows v ∧ optionRows plt = pltRows v := by
  obtain ⟨hh,hp,hd⟩ := input_stages hit
  cases v with
  | mk order header programs entries main plt vh vp vd vr =>
    have eq := Except.ok.inj (vh.symm.trans hh)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have eq := Except.ok.inj (vp.symm.trans hp)
    cases eq
    have eq := Except.ok.inj (vd.symm.trans hd)
    cases eq
    exact ⟨main,plt,vr,rfl,rfl⟩

theorem role_selector_append (input : Input) (idx : Fin (256^8)) (tag : Nat) (other : tag ≠ 29) :
    RuntimeRoles.selector (append input idx).rows tag = RuntimeRoles.selector input.rows tag := by
  have filtered : (append input idx).rows.filter (fun row : RuntimeRoles.Dynamic => row.1.val == tag) =
      input.rows.filter (fun row : RuntimeRoles.Dynamic => row.1.val == tag) := by
    change (input.rows ++ [(RuntimeSlot.pathRow idx : RuntimeRoles.Dynamic)]).filter _ = _
    rw [List.filter_append]
    have h : (RuntimeSlot.pathRow idx : RuntimeRoles.Dynamic).1.val = 29 := rfl
    simp only [List.filter_cons,List.filter_nil,h]
    simp [Ne.symm other]
  unfold RuntimeRoles.selector
  rw [filtered]

/-- The same runtime role reader on the actual appended DYNAMIC entries. -/
theorem discover_frame (input : Input) (idx : Fin (256^8))
    (main : Option (RuntimeRoles.Range src input.order input.programs .main))
    (plt : Option (RuntimeRoles.Range src input.order input.programs .plt))
    (old : RuntimeRoles.discover src input.order input.programs input.rows = .ok (main,plt))
    (sameSize : dst.size=src.size)
    (mainFrame : ∀ r, main=some r → ∀ i : Fin r.extent.size,
      dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val))
    (pltFrame : ∀ r, plt=some r → ∀ i : Fin r.extent.size,
      dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val)) :
    ∃ freshMain freshPlt,
      RuntimeRoles.discover dst input.order input.programs (append input idx).rows = .ok (freshMain,freshPlt) ∧
      optionRows freshMain=optionRows main ∧ optionRows freshPlt=optionRows plt := by
  rw [discover_factored] at old ⊢
  cases hm : roleRead src input.order input.programs input.rows .main 7 8 9 24
      "DT_RELAENT outside ELF64 RELA profile" "incomplete main RELA role" with
  | error err => simp [hm,Bind.bind,Except.bind] at old
  | ok m =>
    cases hp : roleRead src input.order input.programs input.rows .plt 23 2 20 7
        "JMPREL outside RELA runtime profile" "incomplete PLT relocation role" with
    | error err => simp [hm,hp,Bind.bind,Except.bind] at old
    | ok p =>
      simp only [hm,hp,Bind.bind,Except.bind,Pure.pure,Except.pure] at old
      cases old
      obtain ⟨fm,rm,em⟩ := roleRead_frame hm sameSize
        (role_selector_append input idx 7 (by decide))
        (role_selector_append input idx 8 (by decide))
        (role_selector_append input idx 9 (by decide)) mainFrame
      obtain ⟨fp,rp,ep⟩ := roleRead_frame hp sameSize
        (role_selector_append input idx 23 (by decide))
        (role_selector_append input idx 2 (by decide))
        (role_selector_append input idx 20 (by decide)) pltFrame
      exact ⟨fm,fp,by simp only [rm,rp,Bind.bind,Except.bind,Pure.pure,Except.pure],em,ep⟩
end ElfDenotation.RelocationNames
