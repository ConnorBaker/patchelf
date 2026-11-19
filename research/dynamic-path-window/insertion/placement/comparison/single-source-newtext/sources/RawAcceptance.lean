import CompareAccepted
namespace ElfDenotation.SingleSourceNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat RuntimeTrailingRemoval

private theorem nonzero_prefix (read : dynamicPrefix source order pos fuel = .ok rows) :
    ∀ row ∈ rows, row.1.val ≠ 0 := by
  induction fuel generalizing pos rows with
  | zero => cases read
  | succ len ih =>
    unfold dynamicPrefix at read
    cases hr : ((Schema.readRow order (dynamic .elf64) pos).run source).value with
    | error e => simp [hr,Bind.bind,Except.bind] at read
    | ok row =>
      simp only [hr,Bind.bind,Except.bind] at read
      split at read
      · cases read
        simp
      · rename_i live
        cases tail : dynamicPrefix source order (pos + rowSize (dynamic .elf64)) len with
        | error e => simp [tail] at read
        | ok rs =>
          simp only [tail,Pure.pure,Except.pure,Except.ok.injEq] at read
          subst rows
          simpa using And.intro (show row.1.val ≠ 0 by simpa using live) (ih tail)

private theorem guard_ok (read : (if p then (Except.ok () : Except String Unit) else throw msg) = .ok x) : p = true := by
  cases p <;> cases read; rfl

theorem raw_admitted (built : RuntimeNewText.set source text = .ok out) : Admitted source text := by
  unfold RuntimeNewText.set at built
  simp only [Bind.bind,Except.bind,require,Pure.pure,Except.pure] at built
  repeat' split at built <;> try contradiction
  rename_i _ pair head _ programs ps _ payload decoded _ owner selected _ _ path _ _ room
    _ _ cap _ _ apart _ _ vacant _ _ entries _ last next _ _ term idx textFit slotFit
  obtain ⟨order,h⟩ := pair
  obtain ⟨_,_,extent,_,_,prefixRead⟩ := dynamic_stages selected (decode_sound owners decoded).1
  obtain ⟨_,capacity⟩ := of_decide_eq_true (guard_ok cap)
  obtain ⟨tHead,tPht,tDyn,sHead,sPht,sPool⟩ := of_decide_eq_true (guard_ok apart)
  refine ⟨order,h,programs,payload,owner,last,head,ps,decoded,selected,?_⟩
  refine ⟨guard_ok path,nonzero_prefix prefixRead,of_decide_eq_true (guard_ok room),idx,capacity,
    ?_,tHead,tPht,tDyn,sHead,sPht,sPool,guard_ok vacant,guard_ok entries,?_,?_⟩
  · omega
  · change ((Schema.readRow order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16)).run source).value = .ok last
    rw [show owner.offset.val+(payload.rows.length+1)*16 = owner.offset.val+payload.rows.length*16+16 by omega]
    exact next
  · simpa using guard_ok term
theorem all_outcomes (source : Buffer) (text : RoleCore.Text) :
    (RuntimeNewText.set source text).toOption = (set source text).toOption := by
  by_cases admitted : Admitted source text
  · obtain ⟨_,_,_,_,_,_,head,ps,decoded,selected,g⟩ := admitted
    rw [original_bytes head ps decoded selected g,set,run_realize head ps decoded selected g]
    rfl
  · cases old : RuntimeNewText.set source text with
    | ok _ => exact False.elim (admitted (raw_admitted old))
    | error _ =>
      cases fresh : run source text with
      | ok result => exact False.elim (admitted result.admitted)
      | error _ => rw [set,fresh]; rfl
end ElfDenotation.SingleSourceNewText
