import RuntimeTrailingRemoval
import RoleFacts
import SharedLoadGeometry
namespace ElfDenotation.RuntimeTrailingRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
open SharedDynamicFormat
theorem prefix_row (observed : dynamicPrefix source order offset fuel = .ok rows)
    (i : Nat) (inside : i < rows.length) :
    ((Schema.readRow order (dynamic .elf64) (offset+i*rowSize (dynamic .elf64))).run source).value = .ok rows[i] := by
  induction fuel generalizing offset rows i with
  | zero => cases observed
  | succ fuel ih =>
    unfold dynamicPrefix at observed
    cases headRead : ((Schema.readRow order (dynamic .elf64) offset).run source).value with
    | error error => simp [headRead,Bind.bind,Except.bind] at observed
    | ok head =>
      simp only [headRead,Bind.bind,Except.bind] at observed
      split at observed
      · simp only [Pure.pure,Except.pure,Except.ok.injEq] at observed
        subst rows
        simp at inside
      · cases tailRead : dynamicPrefix source order (offset+rowSize (dynamic .elf64)) fuel with
        | error error => simp [tailRead] at observed
        | ok tail =>
          simp only [tailRead,Pure.pure,Except.pure,Except.ok.injEq] at observed
          subst rows
          cases i with
          | zero => simpa using headRead
          | succ i => simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
                (ih tailRead i (by simpa using inside))


theorem prefix_of_rows (rows : List NameOnly.RuntimeCore.Dynamic)
    (nonzero : ∀ row ∈ rows, row.1.val ≠ 0) (enough : rows.length < fuel)
    (readRows : ∀ i : Fin rows.length,
      ((Schema.readRow order (dynamic .elf64) (offset+i.val*16)).run source).value = .ok rows[i.val])
    (stop : NameOnly.RuntimeCore.Dynamic) (zero : stop.1.val = 0)
    (readStop : ((Schema.readRow order (dynamic .elf64) (offset+rows.length*16)).run source).value = .ok stop) :
    dynamicPrefix source order offset fuel = .ok rows := by
  induction rows generalizing offset fuel with
  | nil =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => simp_all [dynamicPrefix,Bind.bind,Except.bind,Pure.pure,Except.pure]
  | cons row rows ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have first := readRows ⟨0,by simp⟩
      simp only [List.getElem_cons_zero,Nat.zero_mul,Nat.add_zero] at first
      have tail := ih (fun r member => nonzero r (by simp [member])) (by simpa using enough)
        (fun i => by
          have next := readRows ⟨i.val+1,by simp⟩
          simpa only [List.getElem_cons_succ,
            show offset+(i.val+1)*16 = (offset+16)+i.val*16 by omega] using next)
        (by simpa only [List.length_cons,
          show offset+(rows.length+1)*16 = (offset+16)+rows.length*16 by omega] using readStop)
      have live := nonzero row (by simp)
      simp [dynamicPrefix,first,live,show rowSize (dynamic .elf64) = 16 from rfl,tail,Bind.bind,Except.bind,Pure.pure,Except.pure]



structure Resources (source : Buffer) (h : HeaderValues .elf64) (owner : Program)
    (payload : Payload) (kept : List NameOnly.RuntimeCore.Dynamic) (last : NameOnly.RuntimeCore.Dynamic) : Prop where
  rows : payload.rows = kept ++ [last]
  path : last.1.val = 15 ∨ last.1.val = 29
  unique : ∀ r ∈ kept, retained r = true
  nonzero : ∀ r ∈ kept, r.1.val ≠ 0
  capacity : kept.length < owner.fileSize.val/16
  headerFits : 64 ≤ source.size
  rowFits : owner.offset.val+kept.length*16+16 ≤ source.size
  header : 64 ≤ owner.offset.val+kept.length*16
  pht : Apart h.phoff.val (h.phnum.val*56) (owner.offset.val+kept.length*16) 8
  pool : Apart payload.pool.offset payload.pool.size (owner.offset.val+kept.length*16) 8

local instance : DecidableEq NameOnly.RuntimeCore.Dynamic := by
  change DecidableEq (Word .elf64 × Word .elf64 × Unit)
  infer_instance

instance resourcesDecidable : Decidable (Resources source h owner payload kept last) :=
  decidable_of_iff
    (payload.rows = kept ++ [last] ∧ (last.1.val = 15 ∨ last.1.val = 29) ∧
     (∀ r ∈ kept, retained r = true) ∧ (∀ r ∈ kept, r.1.val ≠ 0) ∧
     kept.length < owner.fileSize.val/16 ∧ 64 ≤ source.size ∧
     owner.offset.val+kept.length*16+16 ≤ source.size ∧ 64 ≤ owner.offset.val+kept.length*16 ∧
     Apart h.phoff.val (h.phnum.val*56) (owner.offset.val+kept.length*16) 8 ∧
     Apart payload.pool.offset payload.pool.size (owner.offset.val+kept.length*16) 8)
    ⟨fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,
      x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.2⟩,
     fun g => ⟨g.rows,g.path,g.unique,g.nonzero,g.capacity,g.headerFits,g.rowFits,g.header,g.pht,g.pool⟩⟩

theorem format_frame (source target : Buffer) (sourceFits : 16 ≤ source.size)
    (targetFits : 16 ≤ target.size) (same : ∀ i : Fin 16, target.byte i.val = source.byte i.val) :
    (readFormat.run target).value = (readFormat.run source).value := by
  have bytes : ((⟨0⟩ : Span 16).field target (by change 0+16 ≤ target.size; omega)).getBytes target.bytes =
      ((⟨0⟩ : Span 16).field source (by change 0+16 ≤ source.size; omega)).getBytes source.bytes := by
    funext i
    have ti : i.val < target.size := by have := i.isLt; omega
    have si : i.val < source.size := by have := i.isLt; omega
    simpa [Buffer.byte,ti,si,Span.field,Field.getBytes,Field.index] using same i
  simp only [readFormat,GrowRead.value_bind]
  rw [GrowRead.readSpan_field (⟨0⟩ : Span 16) target (by change 0+16 ≤ target.size;omega),
    GrowRead.readSpan_field (⟨0⟩ : Span 16) source (by change 0+16 ≤ source.size;omega),bytes]
  congr 1
  funext bytes
  split <;> split <;>
    simp only [GrowRead.value_bind,GrowRead.value_require,GrowRead.value_pure_instance,GrowRead.value_fail]

theorem header_frame (head : runtimeHeader source = .ok (order,h))
    (sz : target.size=source.size) (fits : 64 ≤ source.size)
    (same : ∀ i : Fin 64, target.byte i.val = source.byte i.val) :
    runtimeHeader target = .ok (order,h) := by
  have formatEq := format_frame source target (by omega) (by omega)
    (fun i => same ⟨i.val,by have := i.isLt; omega⟩)
  have headerEq (order : ByteOrder) :
      ((readHeader ⟨.elf64,order⟩).run target).value =
        ((readHeader ⟨.elf64,order⟩).run source).value := by
    have left : (⟨0⟩ : Span (rowSize (header .elf64))).Fits target := by change 0+64 ≤ target.size; omega
    have right : (⟨0⟩ : Span (rowSize (header .elf64))).Fits source := by change 0+64 ≤ source.size; omega
    simp only [readHeader,Schema.readRow,GrowRead.value_bind]
    simp only [GrowRead.readSpan,left,right,↓reduceIte,Bind.bind,Except.bind,
      GrowRead.value_pure_instance,Nat.zero_add]
    apply congrArg Except.ok
    apply congrArg (headerValuesEquiv .elf64)
    apply congrArg (Schema.interpret order (header .elf64))
    exact funext (fun i => same ⟨i.val,i.isLt⟩)
  unfold runtimeHeader at head ⊢
  rw [formatEq]
  cases fmt : (readFormat.run source).value with
  | error error => simpa only [fmt,Bind.bind,Except.bind] using head
  | ok format => simpa only [fmt,Bind.bind,Except.bind,headerEq format.order,sz] using head

theorem dynamic_stages (selected : programs.filter (fun p => p.kind.val == 2) = [owner])
    (read : readDynamic source order programs = .ok rows) :
    (programs.all fun p => p.kind.val != 1 || (p.fileSize.val ≤ p.memorySize.val &&
      p.offset.val+p.fileSize.val ≤ source.size && p.address.val+p.memorySize.val ≤ 2^64)) = true ∧
    owner.fileSize.val ≤ owner.memorySize.val ∧
    ∃ extent : Extent source programs, mapExtent source programs owner.address.val owner.fileSize.val = .ok extent ∧
      extent.offset = owner.offset.val ∧ dynamicPrefix source order extent.offset (extent.size/16) = .ok rows := by
  unfold readDynamic at read
  simp only [selected,Pure.pure,Except.pure,Bind.bind,Except.bind] at read
  by_cases valid : (programs.all fun p => p.kind.val != 1 || (p.fileSize.val ≤ p.memorySize.val &&
    p.offset.val+p.fileSize.val ≤ source.size && p.address.val+p.memorySize.val ≤ 2^64)) = true
  · simp only [require,valid,↓reduceIte,Pure.pure,Except.pure] at read
    by_cases mem : owner.fileSize.val ≤ owner.memorySize.val
    · simp only [mem,decide_true,↓reduceIte] at read
      cases mapped : mapExtent source programs owner.address.val owner.fileSize.val with
      | error e => simp [mapped] at read
      | ok extent =>
        simp only [mapped] at read
        by_cases origin : extent.offset = owner.offset.val
        · exact ⟨valid,mem,extent,rfl,origin,by simpa [origin,require,Pure.pure,Except.pure,show rowSize (dynamic .elf64)=16 from rfl] using read⟩
        · simp [origin] at read
    · simp [mem] at read
  · have bad : (programs.all fun p => p.kind.val != 1 || (p.fileSize.val ≤ p.memorySize.val &&
        p.offset.val+p.fileSize.val ≤ source.size && p.address.val+p.memorySize.val ≤ 2^64)) = false :=
      Bool.eq_false_iff.mpr valid
    simp only [require,bad,Bool.false_eq_true,↓reduceIte] at read
    cases read


theorem text_frame (sz : target.size=source.size) (fits : base+size ≤ source.size)
    (same : ∀ i : Fin size, target.byte (base+i.val)=source.byte (base+i.val)) :
    RoleCore.readText target base size index = RoleCore.readText source base size index := by
  have value : ((cstringAt base size index).run target).value = ((cstringAt base size index).run source).value := by
    by_cases inside : index < size
    · have sf : (⟨base+index⟩ : Span (size-index)).Fits source := by dsimp [Span.Fits]; omega
      have tf : (⟨base+index⟩ : Span (size-index)).Fits target := by dsimp [Span.Fits]; omega
      have bytes : ((⟨base+index⟩ : Span (size-index)).field target tf).getBytes target.bytes =
          ((⟨base+index⟩ : Span (size-index)).field source sf).getBytes source.bytes := by
        funext i
        have small : index+i.val < size := by have := i.isLt; omega
        have oldBound : base+(index+i.val) < source.size := by omega
        have newBound : base+(index+i.val) < target.size := by omega
        simpa [Span.field,Field.getBytes,Field.index,Buffer.byte,oldBound,newBound,Nat.add_assoc] using same ⟨index+i.val,small⟩
      simp only [cstringAt,GrowRead.value_bind_def,GrowRead.value_require,inside,decide_true,↓reduceIte,
        GrowRead.value_pure_instance,Bind.bind,Except.bind]
      rw [GrowRead.readSpan_field _ target tf,GrowRead.readSpan_field _ source sf,bytes]
    · simp [cstringAt,GrowRead.value_bind_def,GrowRead.value_require,inside,Bind.bind,Except.bind]
  have attachOk {result : Except String (List UInt8)} {bytes : List UInt8} (h : result=.ok bytes) :
      MonadAttach.attach result = .ok ⟨bytes,h⟩ := by cases h; rfl
  have attachError {result : Except String (List UInt8)} {e : String} (h : result=.error e) :
      MonadAttach.attach result = .error e := by cases h; rfl
  cases old : ((cstringAt base size index).run source).value with
  | error e =>
    have fresh := value.trans old
    simp only [RoleCore.readText,attachError old,attachError fresh,Bind.bind,Except.bind]
  | ok bytes =>
    have fresh := value.trans old
    simp only [RoleCore.readText,attachOk old,attachOk fresh,Bind.bind,Except.bind,Pure.pure,Except.pure]



theorem table_frame (head : runtimeHeader source = .ok (order,h))
    (targetHead : runtimeHeader target = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (same : ∀ i < h.phnum.val, ∀ j : Fin 56,
      target.byte (h.phoff.val+i*56+j.val)=source.byte (h.phoff.val+i*56+j.val)) :
    readPrograms target order h = .ok programs := by
  rw [ProgramTableMeaning.runtime_table targetHead]
  have eq := (ProgramTableMeaning.runtime_table head).symm.trans ps
  rw [←eq]
  apply congrArg Except.ok
  apply List.map_congr_left
  intro i hi
  unfold ProgramTableMeaning.row
  apply congrArg (programInterpret _)
  exact funext (fun j => same i (List.mem_range.mp hi) j)

theorem dynamic_frame (sz : target.size=source.size)
    (selected : programs.filter (fun p => p.kind.val == 2) = [owner])
    (read : readDynamic source order programs = .ok oldRows)
    (observedPrefix : dynamicPrefix target order owner.offset.val (owner.fileSize.val/16) = .ok rows) :
    readDynamic target order programs = .ok rows := by
  obtain ⟨valid,mem,extent,mapped,origin,_⟩ := dynamic_stages selected read
  have fields := RoleCore.mapExtent_fields mapped
  let newExtent : Extent target programs := ⟨extent.address,extent.offset,extent.size,extent.noWrap,extent.mapping,sz ▸ extent.fits⟩
  have newMap := SharedLoadGeometry.mapExtent_complete newExtent
  change mapExtent target programs extent.address extent.size = .ok newExtent at newMap
  rw [fields.1,fields.2] at newMap
  simp only [readDynamic,sz,valid,require,↓reduceIte,selected,Pure.pure,Except.pure,Bind.bind,Except.bind,
      mem,decide_true,newMap,newExtent,origin,beq_self_eq_true,show rowSize (dynamic .elf64)=16 from rfl]
  simpa only [fields.2] using observedPrefix

theorem pool_frame (sz : target.size=source.size)
    (read : decodePool owners source programs oldRows = .ok pool)
    (refs : references owners oldRows = references owners rows) :
    decodePool owners target programs rows = .ok pool := by
  obtain ⟨choice,oldPool,poolMap,poolOrigin⟩ := decodePool_sound owners read
  have poolFields := RoleCore.mapExtent_fields poolMap
  let newPool : Extent target programs := ⟨oldPool.address,oldPool.offset,oldPool.size,oldPool.noWrap,oldPool.mapping,sz ▸ oldPool.fits⟩
  have newPoolMap := SharedLoadGeometry.mapExtent_complete newPool
  change mapExtent target programs oldPool.address oldPool.size = .ok newPool at newPoolMap
  rw [poolFields.1,poolFields.2] at newPoolMap
  have poolChoice : ownerValues owners poolOwner rows = .ok (some (pool.address,pool.size)) := by
    simpa only [ownerValues,refs] using choice
  simp only [decodePool,poolChoice,newPoolMap,Bind.bind,Except.bind,Pure.pure,Except.pure,newPool,poolOrigin]

/-- Useful source conditions are actual source-runtime reads and finite source
geometry, never the future target decoder or the constructor's postcondition. -/
theorem remove_useful (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p => p.kind.val == 2) = [owner])
    (g : Resources source h owner payload kept last) :
    ∃ target, remove source = .ok target ∧ target.size=source.size ∧ runtime source=.ok payload ∧
      runtime target=.ok ⟨payload.rows.filter retained,payload.pool,payload.entries.filter (retained ·.row)⟩ ∧
      ∀ i, i < owner.offset.val+kept.length*16 ∨ owner.offset.val+kept.length*16+8 ≤ i →
        target.byte i=source.byte i := by
  have sourceDecode := decode_sound owners decoded
  obtain ⟨valid,mem,extent,mapped,origin,walked⟩ := dynamic_stages selected sourceDecode.1
  have fields := RoleCore.mapExtent_fields mapped
  rw [origin,fields.2,g.rows] at walked
  have readLast := prefix_row (rows := kept++[last]) walked kept.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl kept.length),Nat.sub_self,List.getElem_cons_zero] at readLast
  let off := owner.offset.val+kept.length*16
  let target := emit source order off last g.rowFits
  have frame (i : Nat) (away : i < off ∨ off+8 ≤ i) : target.byte i=source.byte i := emit_tag_frame readLast i away
  have sz : target.size=source.size := rfl
  have targetHead := header_frame head sz g.headerFits (fun i => frame i.val (Or.inl (i.isLt.trans_le g.header)))
  have targetPrograms : readPrograms target order h = .ok programs := by
    apply table_frame head targetHead ps
    intro i inside j
    apply frame
    have hj : j.val < 56 := j.isLt
    rcases g.pht with apart|apart <;> dsimp [off] <;> omega
  have targetPrefix : dynamicPrefix target order owner.offset.val (owner.fileSize.val/16) = .ok kept := by
    apply prefix_of_rows (stop := stop last) kept g.nonzero g.capacity
    · intro i
      have old := prefix_row walked i.val (by have := i.isLt; simp; omega)
      rw [List.getElem_append_left i.isLt] at old
      have replay := (Schema.readRow order (dynamic .elf64) (owner.offset.val+i.val*16)).replay
        source target kept[i.val] old (by omega) (by
          intro j member
          have bounds := Schema.readRow_support order (dynamic .elf64) (owner.offset.val+i.val*16) source j member
          symm
          apply frame
          left
          have := i.isLt
          change _ ≤ j ∧ j < _+16 at bounds
          dsimp [off]
          omega)
      exact congrArg Outcome.value replay |>.trans old
    · rfl
    · exact emit_stop
  have targetDynamic := dynamic_frame sz selected sourceDecode.1 targetPrefix
  have referencesSame : references owners payload.rows = references owners kept := by
    have none : (registry owners).lookup last.1.val = none := by rcases g.path with path|path <;> rw [path] <;> decide
    simp [references,g.rows,rowReferences_eq,none]
  obtain ⟨_,oldPool,poolMap,poolOrigin⟩ := decodePool_sound owners sourceDecode.2.1
  have poolFields := RoleCore.mapExtent_fields poolMap
  have targetPool := pool_frame sz sourceDecode.2.1 referencesSame
  have keptRows : payload.rows.filter retained = kept := by
    rw [g.rows,List.filter_append,List.filter_eq_self.mpr g.unique]
    rcases g.path with path|path <;> simp [retained,path]
  have oldEntries := List.mapM_eq_ok_iff_forall₂.mp sourceDecode.2.2
  have filtered := List.rel_filter (p := retained) (q := fun e => retained e.row)
    (fun r e observed => by
      have rowEq := (RoleCore.entry_sound observed).1
      change retained r = true ↔ retained e.row = true
      rw [rowEq]) oldEntries
  rw [keptRows] at filtered
  have targetEntries : kept.mapM (decodeEntry target payload.pool) = .ok (payload.entries.filter (retained ·.row)) := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply filtered.imp
    intro row entry observed
    have texts : ∀ index, RoleCore.readText target payload.pool.offset payload.pool.size index =
        RoleCore.readText source payload.pool.offset payload.pool.size index := by
      intro index
      apply text_frame sz
      · rw [←poolOrigin,←poolFields.2]; exact oldPool.fits
      · intro i
        apply frame
        rcases g.pool with apart|apart <;> have := i.isLt <;> dsimp [off] <;> omega
    simpa only [decodeEntry,texts] using observed
  have all : kept.reverse.all retained = true := by simpa only [List.all_eq_true,List.mem_reverse] using g.unique
  have layout : 64 ≤ off ∧ Apart h.phoff.val (h.phnum.val*56) off 8 ∧ Apart payload.pool.offset payload.pool.size off 8 :=
    ⟨g.header,g.pht,g.pool⟩
  refine ⟨target,?_,sz,?_,?_,frame⟩
  · simp only [remove,head,Bind.bind,Except.bind,ps,decoded,selected,g.rows,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.length_reverse,all]
    rcases g.path with path|path <;>
      simp [path,require,g.rowFits,layout,off,target,Pure.pure,Except.pure]
  · simp [runtime,head,ps,decoded,Bind.bind,Except.bind]
  · simp only [runtime,targetHead,targetPrograms,SharedDynamicFormat.decode,targetDynamic,targetPool,targetEntries,
      keptRows,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.RuntimeTrailingRemoval
