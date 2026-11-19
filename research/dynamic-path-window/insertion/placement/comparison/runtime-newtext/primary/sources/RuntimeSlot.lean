import RuntimePoolPreservation
namespace ElfDenotation.RuntimeSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def pathRow (index : Fin (256^8)) : NameOnly.RuntimeCore.Dynamic := (⟨29,by decide⟩,index,())
def emit (source : Buffer) (order : ByteOrder) (base : Nat) (index : Fin (256^8))
    (fit : base+16≤source.size) : Buffer :=
  (⟨base⟩ : Span 16).update source fit ((Schema.interpret order (dynamic .elf64)).symm (pathRow index))
@[simp] theorem emit_size : (emit source order base index fit).size=source.size := rfl

theorem frame (i : Nat) (apart : i<base ∨ base+16≤i) :
    (emit source order base index fit).byte i=source.byte i := by
  by_cases bound : i<source.size
  · simp [emit,Span.update,Span.field,Buffer.byte,bound,Field.putBytes,
      show ¬(base≤i ∧ i<base+16) by omega]
  · simp [Buffer.byte,bound]

theorem realize (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok  programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok  payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (index : Fin (256^8)) (text : RoleCore.Text)
    (name : RoleCore.readText source payload.pool.offset payload.pool.size index.val = .ok  text)
    (nonzero : ∀r∈payload.rows,r.1.val≠0)
    (capacity : payload.rows.length+1<owner.fileSize.val/16)
    (headerFit : 64≤source.size)
    (fit : owner.offset.val+payload.rows.length*16+16≤source.size)
    (headAway : 64≤owner.offset.val+payload.rows.length*16)
    (phtAway : Apart h.phoff.val (h.phnum.val*56) (owner.offset.val+payload.rows.length*16) 16)
    (poolAway : Apart payload.pool.offset payload.pool.size (owner.offset.val+payload.rows.length*16) 16)
    (last : NameOnly.RuntimeCore.Dynamic) (zero : last.1.val=0)
    (following : ((Schema.readRow order (dynamic .elf64)
      (owner.offset.val+(payload.rows.length+1)*16)).run source).value = .ok  last) :
    runtime (emit source order (owner.offset.val+payload.rows.length*16) index fit)=
      .ok ⟨payload.rows++[pathRow index],payload.pool,payload.entries++[⟨pathRow index,some text⟩]⟩ := by
  let base := owner.offset.val+payload.rows.length*16
  let target := emit source order base index fit
  have sz : target.size=source.size := rfl
  have fr (i : Nat) (away : i<base ∨ base+16≤i) : target.byte i=source.byte i := frame i away
  have th := header_frame head sz headerFit (fun i=>fr i.val (Or.inl (by have := i.isLt; omega)))
  have tp : readPrograms target order h = .ok  programs := by
    apply table_frame head th ps
    intro i hi j
    apply fr
    have := j.isLt
    rcases phtAway with l|r <;> dsimp [base] <;> omega
  have dec := decode_sound owners decoded
  obtain ⟨_,_,extent,mapped,origin,walk⟩ := dynamic_stages selected dec.1
  have fields := RoleCore.mapExtent_fields mapped
  rw [origin,fields.2] at walk
  have walked : dynamicPrefix target order owner.offset.val (owner.fileSize.val/16) = .ok (payload.rows++[pathRow index]) := by
    apply prefix_of_rows (stop:=last) (payload.rows++[pathRow index])
    · intro row member
      rcases List.mem_append.mp member with old|new
      · exact nonzero row old
      · have equal : row=pathRow index := by simpa using new
        rw [equal]; change (29:Nat)≠0; omega
    · simpa using capacity
    · intro i
      by_cases old : i.val<payload.rows.length
      · have read := prefix_row walk i.val old
        have replay := (Schema.readRow order (dynamic .elf64) (owner.offset.val+i.val*16)).replay
          source target payload.rows[i.val] read (by omega) (by
            intro point member
            have bounds := Schema.readRow_support order (dynamic .elf64) (owner.offset.val+i.val*16) source point member
            change _≤point ∧ point<_+16 at bounds
            symm; apply fr; left; dsimp [base]; omega)
        simpa [List.getElem_append_left old] using congrArg Outcome.value replay |>.trans read
      · have atEnd : i.val=payload.rows.length := by have := i.isLt; simp at this; omega
        have freshRead := Schema.readRow_update order (dynamic .elf64) source (⟨base⟩:Span 16) fit (pathRow index)
        change ((Schema.readRow order (dynamic .elf64) base).run target).value = .ok (pathRow index) at freshRead
        convert freshRead using 1 <;> simp [atEnd,base]
    · exact zero
    · have replay := (Schema.readRow order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16)).replay
        source target last following (by omega) (by
          intro point member
          have bounds := Schema.readRow_support order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16) source point member
          change _≤point ∧ point<_+16 at bounds
          symm; apply fr; right; dsimp [base]; omega)
      simpa using congrArg Outcome.value replay |>.trans following
  have td := dynamic_frame sz selected dec.1 walked
  have refs : references owners payload.rows=references owners (payload.rows++[pathRow index]) := by
    have no : (registry owners).lookup (pathRow index).1.val=none := by
      change (registry owners).lookup 29 = none
      decide
    simp [references,rowReferences_eq,no]
  have pool := pool_frame sz dec.2.1 refs
  obtain ⟨_,oldPool,oldMap,oldOrigin⟩ := decodePool_sound owners dec.2.1
  have pf := RoleCore.mapExtent_fields oldMap
  have textFrame : ∀i,RoleCore.readText target payload.pool.offset payload.pool.size i=
      RoleCore.readText source payload.pool.offset payload.pool.size i := by
    intro i
    apply text_frame sz
    · rw [←oldOrigin,←pf.2]; exact oldPool.fits
    · intro j; apply fr
      have := j.isLt
      rcases poolAway with l|r <;> dsimp [base] <;> omega
  have entries : (payload.rows++[pathRow index]).mapM (decodeEntry target payload.pool) = .ok (payload.entries++[⟨pathRow index,some text⟩]) := by
    have entryEq : decodeEntry target payload.pool = decodeEntry source payload.pool := by
      funext row
      simp only [decodeEntry,textFrame]
    have old : payload.rows.mapM (decodeEntry target payload.pool) = .ok payload.entries := by
      rw [entryEq]; exact dec.2.2
    have added : decodeEntry target payload.pool (pathRow index) = .ok ⟨pathRow index,some text⟩ := by
      simp [decodeEntry,pathRow,RoleCore.stringTag,textFrame,name,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [List.mapM_append,old,List.mapM_cons,List.mapM_nil,added,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  change runtime target= _
  simp [runtime,th,tp,SharedDynamicFormat.decode,td,pool,entries,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.RuntimeSlot
