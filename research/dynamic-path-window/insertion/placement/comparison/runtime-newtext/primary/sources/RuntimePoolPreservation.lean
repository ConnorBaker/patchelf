import RuntimePoolText
namespace ElfDenotation.RuntimePoolText
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval NameOnly.RuntimeCore

theorem prefix_frame (walk : NameOnly.RuntimeCore.dynamicPrefix source order offset fuel = .ok rows)
    (sz : target.size=source.size)
    (same : ∀ i < fuel*16, target.byte (offset+i)=source.byte (offset+i)) :
    NameOnly.RuntimeCore.dynamicPrefix target order offset fuel = .ok rows := by
  induction fuel generalizing offset rows with
  | zero => cases walk
  | succ fuel ih =>
    unfold NameOnly.RuntimeCore.dynamicPrefix at walk ⊢
    cases read : ((Schema.readRow order (dynamic .elf64) offset).run source).value with
    | error e => simp [read,Bind.bind,Except.bind] at walk
    | ok row =>
      have replay := (Schema.readRow order (dynamic .elf64) offset).replay source target row read
        (by omega) (by
          intro point member
          have bounds := Schema.readRow_support order (dynamic .elf64) offset source point member
          change offset ≤ point ∧ point < offset+16 at bounds
          have eq := same (point-offset) (by omega)
          have atPoint : offset+(point-offset)=point := by omega
          rw [atPoint] at eq
          exact eq.symm)
      have fresh := congrArg Outcome.value replay |>.trans read
      simp only [fresh,read,Bind.bind,Except.bind] at walk ⊢
      split at walk
      · simp_all
      · rename_i live
        simp only [live]
        cases tail : NameOnly.RuntimeCore.dynamicPrefix source order (offset+16) fuel with
        | error e => simp [show rowSize (dynamic .elf64)=16 from rfl,tail] at walk
        | ok rest =>
            have next := ih tail (fun i hi => by
              have eq := same (16+i) (by omega)
              simpa [Nat.add_assoc] using eq)
            simpa [show rowSize (dynamic .elf64)=16 from rfl,tail,next,Bind.bind,Except.bind] using walk

theorem entry_transport (observed : decodeEntry source pool row = .ok entry)
    (texts : ∀ text, entry.row = row → entry.text = some text →
      RoleCore.readText source pool.offset pool.size row.2.1.val = .ok text →
      RoleCore.readText target pool.offset pool.size row.2.1.val = .ok text) :
    decodeEntry target pool row = .ok entry := by
  by_cases tagged : RoleCore.stringTag row.1.val = true
  · unfold decodeEntry at observed ⊢
    simp only [tagged,↓reduceIte] at observed ⊢
    cases read : RoleCore.readText source pool.offset pool.size row.2.1.val with
    | error e => simp [read,Bind.bind,Except.bind] at observed
    | ok text =>
      have identity : (⟨row,some text⟩ : RoleCore.Entry) = entry := by
        simpa [read,Bind.bind,Except.bind,Pure.pure,Except.pure] using observed
      subst entry
      simp [texts text rfl rfl read,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · have no : RoleCore.stringTag row.1.val = false := Bool.eq_false_iff.mpr tagged
    simpa [decodeEntry,no,Bind.bind,Except.bind] using observed

theorem preserve (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p => p.kind.val == 2) = [owner])
    (text : RoleCore.Text) (position : Nat) (fit : position+(text.val.length+1) ≤ source.size)
    (headerFit : 64 ≤ source.size)
    (headerAway : 64 ≤ position)
    (programAway : Apart h.phoff.val (h.phnum.val*56) position (text.val.length+1))
    (dynamicAway : Apart owner.offset.val owner.fileSize.val position (text.val.length+1))
    (stringsAway : ∀ entry ∈ payload.entries, ∀ old, entry.text = some old →
      Apart (payload.pool.offset+entry.row.2.1.val) (old.val.length+1) position (text.val.length+1)) :
    runtime (write source position text fit) = .ok payload := by
  let target := write source position text fit
  have sz : target.size=source.size := rfl
  have frame (i : Nat) (outside : i<position ∨ position+text.val.length+1≤i) :
      target.byte i=source.byte i := write_frame i outside
  have th := header_frame head sz headerFit (fun i => frame i.val (Or.inl (by have := i.isLt; omega)))
  have tp : readPrograms target order h = .ok programs := by
    apply table_frame head th ps
    intro i hi j
    apply frame
    have := j.isLt
    rcases programAway with l|r <;> omega
  have dec := decode_sound owners decoded
  obtain ⟨_,_,extent,mapped,origin,walk⟩ := dynamic_stages selected dec.1
  have fields := RoleCore.mapExtent_fields mapped
  have fits : owner.offset.val+owner.fileSize.val≤source.size := by
    have := extent.fits
    rw [origin,fields.2] at this
    exact this
  have td : readDynamic target order programs = .ok payload.rows := by
    apply dynamic_frame sz selected dec.1
    rw [origin,fields.2] at walk
    apply prefix_frame walk sz
    intro i hi
    apply frame
    have whole : i < owner.fileSize.val := by
      have := Nat.div_mul_le_self owner.fileSize.val 16
      omega
    rcases dynamicAway with l|r <;> omega
  have pool := pool_frame sz dec.2.1 rfl
  obtain ⟨_,oldPool,oldMap,oldOrigin⟩ := decodePool_sound owners dec.2.1
  have pf := RoleCore.mapExtent_fields oldMap
  have poolFits : payload.pool.offset+payload.pool.size≤source.size := by
    rw [←oldOrigin,←pf.2]; exact oldPool.fits
  have entries : payload.rows.mapM (decodeEntry target payload.pool) = .ok payload.entries := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    have old := List.mapM_eq_ok_iff_forall₂.mp dec.2.2
    apply List.forall₂_of_length_eq_of_get old.length_eq
    intro i hi hj
    apply entry_transport (old.get hi hj)
    intro name rowEq textEq read
    apply readText_preserved source _ _ _ _ name text fit poolFits read
    rw [←rowEq]
    exact stringsAway _ (List.getElem_mem hj) name textEq
  change runtime target = .ok payload
  simp [runtime,th,tp,SharedDynamicFormat.decode,td,pool,entries,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.RuntimePoolText
