import TrailingReactivation
import StrippedRemovalEffect

namespace ElfDenotation.TrailingReactivation
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction SharedLoadGeometry TrailingPathRemoval StrippedRemoval

private theorem pool_after (before : DirectBoundary.Boundary src) (g : Resources before kept last)
    (sz : dst.size = src.size)
    (frame : ∀ i, i < position before kept.length ∨ position before kept.length+8 ≤ i → dst.byte i = src.byte i)
    (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size last.2.1.val = .ok text) :
    let p := before.image.dynamic.pool
    required kept 5 = .ok p.address ∧ required kept 10 = .ok p.size ∧
    ∃ e : Extent dst before.image.programs, mapExtent dst before.image.programs p.address p.size = .ok e ∧
      readText dst e.offset e.size last.2.1.val = .ok text := by
  intro p
  obtain ⟨addr,size,old,mapped,off⟩ := SharedDynamicFormat.decodePool_selected
    (SharedDynamicFormat.decode_sound dynamicOwners (NeededSourceFacts.source_payload before)).2.1
  change required before.image.dynamic.rows 5 = .ok p.address at addr
  change required before.image.dynamic.rows 10 = .ok p.size at size
  have keptTag (tag : Nat) (different : last.1.val ≠ tag) :
      required before.image.dynamic.rows tag = required kept tag := by
    unfold required
    rw [g.rows,selector_without_last kept last different]
  have away (tag : Nat) (a : tag ≠ 15) (b : tag ≠ 29) : last.1.val ≠ tag := by
    rcases g.path with h|h <;> omega
  rw [keptTag 5 (away _ (by decide) (by decide))] at addr
  rw [keptTag 10 (away _ (by decide) (by decide))] at size
  have fields := mapExtent_fields mapped
  let e : Extent dst before.image.programs := ⟨old.address,old.offset,old.size,old.noWrap,old.mapping,sz ▸ old.fits⟩
  have mapped' := mapExtent_complete e
  change mapExtent dst before.image.programs old.address old.size = .ok e at mapped'
  rw [fields.1,fields.2] at mapped'
  refine ⟨addr,size,e,mapped',?_⟩
  change readText dst old.offset old.size last.2.1.val = .ok text
  rw [off,fields.2]
  apply readText_shift src dst _ _ _ _ _ _ name (by rfl)
  · simpa [sz,←off,←fields.2] using old.fits
  · intro i
    apply frame
    rcases g.pool with disj|disj <;> have := i.isLt <;> omega

private theorem activate_rows {file : Buffer} {p : NameOnly.RuntimeCore.Program}
    {programs : List NameOnly.RuntimeCore.Program} {pool : Extent file programs}
    {last stopRow : NameOnly.RuntimeCore.Dynamic} (mode : RequestedEffects.PathMode)
    (head : runtimeHeader file = .ok (order,h)) (ps : readPrograms file order h = .ok programs)
    (rows : readDynamic file order programs = .ok kept)
    (paths : kept.all (fun r => r.1.val != 15 && r.1.val != 29) = true)
    (selected : programs.filter (fun r => r.kind.val == 2) = [p])
    (space : (kept.length+2)*16 ≤ p.fileSize.val)
    (first : ((Schema.readRow order (dynamic .elf64) (p.offset.val+kept.length*16)).run file).value = .ok (stop last))
    (next : ((Schema.readRow order (dynamic .elf64) (p.offset.val+kept.length*16+16)).run file).value = .ok stopRow)
    (zero : stopRow.1.val=0) (pa : required kept 5 = .ok address) (pz : required kept 10 = .ok size)
    (mapped : mapExtent file programs address size = .ok pool)
    (poolText : readText file pool.offset pool.size last.2.1.val = .ok text)
    (fit : p.offset.val+kept.length*16+16 ≤ file.size) (tag : last.1.val=mode.tag) :
    activate file mode text = .ok (fill file order (p.offset.val+kept.length*16) last fit) := by
  have chosen : (⟨mode.tag,by cases mode <;> decide⟩ : Fin (256^8)) = last.1 := Fin.ext tag.symm
  simp [activate,head,ps,rows,paths,selected,space,first,next,stop,zero,pa,pz,mapped,poolText,fit,
    chosen,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases last
  rfl

private theorem nextSlot (before : DirectBoundary.Boundary src) (g : Resources before keptRows lastRow)
    {dst : Buffer} (sz : dst.size=src.size)
    (frame : ∀ i, i < position before keptRows.length ∨ position before keptRows.length+8 ≤ i → dst.byte i = src.byte i) :
    (keptRows.length+2)*16 ≤ before.image.layout.program.fileSize.val ∧
    ∃ terminal : NameOnly.RuntimeCore.Dynamic, terminal.1.val=0 ∧
      ((Schema.readRow before.image.order (dynamic .elf64) (position before keptRows.length+16)).run dst).value=.ok terminal := by
  let off := position before keptRows.length
  obtain ⟨cap,terminal,zero,stopRead⟩ := source_dynamic_terminal before
  have length : before.image.dynamic.rows.length = keptRows.length+1 := by simp [g.rows]
  rw [length] at cap stopRead
  have space : (keptRows.length+2)*16 ≤ before.image.layout.program.fileSize.val := by omega
  have nextPos : before.image.layout.program.offset.val + (keptRows.length+1)*16 = off+16 := by
    simp [off,position,Nat.add_mul,Nat.add_assoc]
  rw [nextPos] at stopRead
  have nextRead := (Schema.readRow before.image.order (dynamic .elf64) (off+16)).replay
    src dst terminal stopRead (by omega) (by
      intro i hi
      have bounds := Schema.readRow_support before.image.order (dynamic .elf64) (off+16) src i hi
      apply Eq.symm
      apply frame
      right
      change off+16 ≤ i ∧ _ at bounds
      change off+8 ≤ i
      omega)
  exact ⟨space,terminal,zero,(congrArg Outcome.value nextRead).trans stopRead⟩

/-- The caller supplies the old path's mode and text. Placement and every other byte are restored. -/
theorem restore_trailing (before : DirectBoundary.Boundary src)
    (source : DirectBoundary.readBoundary src = .ok before)
    (g : Resources before keptRows lastRow)
    (mode : RequestedEffects.PathMode) (tag : lastRow.1.val = mode.tag)
    (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size lastRow.2.1.val = .ok text) :
    (StrippedRemoval.remove src >>= fun current => activate current mode text) = .ok src := by
  obtain ⟨a,admitted⟩ := StrippedRemoval.admits g
  obtain ⟨fit,built,frame⟩ := StrippedRemoval.wire before g
  let off := position before keptRows.length
  let dst := emit src before.image.order off lastRow fit
  obtain ⟨actual,built',sz,head,ps,rows,_⟩ := StrippedRemoval.runtime_rows before g
  have replaced : actual=dst := Except.ok.inj (built'.symm.trans built)
  subst actual
  obtain ⟨pa,pz,pool,mapped,poolText⟩ := pool_after before g sz frame name
  have kept : keptRows.all (fun r => r.1.val != 15 && r.1.val != 29) = true := by
    simp only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne]
    exact g.unique
  obtain ⟨space,terminal,zero,next⟩ := nextSlot before g sz frame
  have first : ((Schema.readRow before.image.order (dynamic .elf64) off).run dst).value = .ok (stop lastRow) :=
    emit_stop
  have walking := (source_dynamic_prefix before).choose_spec
  have inside : keptRows.length < before.image.dynamic.rows.length := by rw [g.rows]; simp
  have lastRead := dynamicPrefix_row walking keptRows.length inside
  rw [show before.image.dynamic.rows[keptRows.length] = lastRow from by simp [g.rows]] at lastRead
  change ((Schema.readRow before.image.order (dynamic .elf64) off).run src).value = .ok lastRow at lastRead
  have restore := fill_undo lastRead fit
  have afterFit : off+16 ≤ dst.size := by omega
  have action := activate_rows mode head ps rows kept before.image.layout.programSelected space first next zero pa pz mapped poolText afterFit tag
  have perform : StrippedRemoval.remove src = .ok dst := by
    simp only [StrippedRemoval.remove,source,admitted,built',Bind.bind,Except.bind]
  simp only [perform,Bind.bind,Except.bind]
  exact action.trans (congrArg (Except.ok (ε := String)) restore)

end ElfDenotation.TrailingReactivation
