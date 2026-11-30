import ElfTheory.FixedDebug

namespace ElfTheory.FixedDebug
open Editor Header ElfTheory

theorem meaning_prepend (f : Format) (mips : Bool) (va : Nat) (old : List (Nat × Nat)) :
    meaning f mips va (prepend f mips old) = (21,0) :: meaning f mips va old := by
  simp only [meaning,prepend,List.mapIdx_cons]
  apply List.cons_eq_cons.mpr
  refine ⟨by simp [shift],List.ext_getElem (by simp) (fun i _ valid => ?_)⟩
  simp only [List.getElem_mapIdx,List.getElem_map]
  have bound : i < old.length := by simpa using valid
  generalize old[i]'bound = r
  rcases r with ⟨tag,val⟩
  by_cases rel : mips && tag == 0x70000035 <;>
    simp only [shift,rel,Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq,true_and,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have addr : va+2*f.width*(i+1) = va+2*f.width*i+2*f.width := by rw [Nat.mul_add]; omega
  rw [addr,BitVec.ofNat_add]
  apply congrArg BitVec.toNat
  rw [BitVec.add_comm (BitVec.ofNat _ (va+2*f.width*i)),← BitVec.add_assoc,← BitVec.sub_eq_add_neg,BitVec.sub_add_cancel]

theorem null_operand (f : Format) (mips : Bool) (δ : BitVec (8*f.width)) (v : Nat) :
    shift f mips δ (0,v) = (0,v) := by simp [shift]

private theorem filter_prepend (f : Format) (mips : Bool) (rows : List Removal.Row)
    (view : Removal.Row → Option α) (debug : view (21,0) = none)
    (relative : ∀ v, view (0x70000035,v) = none) :
    (prepend f mips rows).filterMap view = rows.filterMap view := by
  simp only [prepend,List.filterMap_cons,debug,List.filterMap_map]
  congr 1
  funext ⟨t,v⟩
  by_cases h : mips && t == 0x70000035
  · obtain ⟨rfl,rfl⟩ : mips = true ∧ t = 0x70000035 := by simpa using h
    simp [shift,relative]
  · simp only [Function.comp_apply,shift,h,Bool.false_eq_true,ite_false]

theorem key_prepend (f : Format) (mips : Bool) (rows : List Removal.Row) :
    Removal.key (prepend f mips rows) = Removal.key rows := by
  apply Prod.ext <;> simp only [Removal.key,NeededRead.values] <;> exact filter_prepend _ _ _ _ rfl (fun _ => rfl)

theorem values_prepend (f : Format) (mips : Bool) (rows : List Removal.Row) :
    NeededRead.values (prepend f mips rows) 1 = NeededRead.values rows 1 :=
  filter_prepend _ _ _ _ rfl (fun _ => rfl)

theorem names_prepend (f : Format) (mips : Bool) (tables : List ByteArray) (rows : List Removal.Row) :
    Removal.names tables (prepend f mips rows) = Removal.names tables rows := by
  simp only [Removal.names,Removal.roleNames,values_prepend]

theorem write_prepend {f : Format} {table : ByteArray} {rows : List Removal.Row} (mips : Bool)
    (source : DynamicRows.scan f table = .ok rows) (room : rows.length+1 ≤ table.size/(2*f.width)) :
    let new := prepend f mips rows
    (DynamicRows.write f table new).size = table.size ∧
      DynamicRows.scan f (DynamicRows.write f table new) = .ok new := by
  obtain ⟨active,term,rfl,_,live,cells⟩ := Dynamic.scanned source
  let set := shift f mips (-BitVec.ofNat _ (2*f.width))
  have tag (r : Removal.Row) : (set r).1 = r.1 := by simp [set,shift]; split <;> rfl
  have bound (r : Removal.Row) (hr : r ∈ active ++ [(0,term)]) :
      r.1 < 256^f.width ∧ r.2 < 256^f.width := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
    exact Dynamic.Named.cellAt_bounded (eq ▸ cells i hi)
  let added : List Removal.Row := (21,0) :: active.map set
  have zero := null_operand f mips (-BitVec.ofNat _ (2*f.width)) term
  have same : prepend f mips (active ++ [(0,term)]) = added ++ [(0,term)] := by simp [prepend,added,set,zero]
  rw [same]
  apply DynamicRows.write_reads f table added term
  · simp only [added,List.forall_mem_cons,List.forall_mem_map,tag]
    exact ⟨by decide,live⟩
  · simp [added] at room ⊢; omega
  · simp only [added,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,List.not_mem_nil,
      false_implies,implies_true,and_true,tag]
    have small : 21 < 256^f.width := by cases f with | mk w b => cases w <;> simp [Format.width,Format.pick]
    refine ⟨⟨⟨small,by omega⟩,?_⟩,bound (0,term) (by simp)⟩
    intro p mem
    obtain ⟨ht,hv⟩ := bound p (List.mem_append_left _ mem)
    refine ⟨ht,?_⟩
    by_cases rel : mips && p.1 == 0x70000035
    · simp only [set,shift,rel,ite_true]
      exact (show 2^(8*f.width) = 256^f.width by rw [Nat.pow_mul]) ▸ BitVec.isLt _
    · simpa [set,shift,rel] using hv

/-- Both directory electors, every stopped row, all three original NEEDED readers,
    complete NOTE state and the byte ranges charged to original subscribers. -/
theorem captures (o : Removal.Original src true)
    (paid : granted o held) :
    (output o).size = src.size ∧
    (∃ f : Removal.Original (output o) true, f.root = o.root ∧ f.rows = wanted o ∧
      f.tables = o.tables ∧ f.lines = o.lines ∧
      meaning f.root.f (f.root.machine == 8) f.root.runtime.va f.rows =
        (21,0) :: meaning o.root.f (o.root.machine == 8) o.root.runtime.va o.rows) ∧
    ResolutionNote.state (output o) = ResolutionNote.state src ∧
    ∀ a ∈ o.routing ++ frame src held, a.bytes (output o) = a.bytes src := by
  obtain ⟨room,license⟩ := Bool.and_eq_true_iff.mp paid
  let mips := o.root.machine == 8
  have wire := (write_prepend mips o.scan (of_decide_eq_true room)).2
  have names := (names_prepend o.root.f mips o.tables o.rows).trans o.nameRead
  obtain ⟨sz,f,keep⟩ := o.captureRows (payload o) (wanted o) wire
    (key_prepend o.root.f mips o.rows) o.lines names (frame src held) license
  obtain ⟨fresh,root,rows,pools,lines⟩ := f
  refine ⟨sz,⟨fresh,root,rows,pools,lines,?_⟩,?_,keep⟩
  · rw [root,rows]; exact meaning_prepend ..
  · change (ResolutionNote.noteState (output o).size).run (output o) = _
    rw [show (output o).size = src.size from sz]
    exact (ResolutionNote.noteState src.size).locality src (output o) fun a ha =>
      keep a (List.mem_append_right _ (List.mem_append_left _ ha))

theorem present (original : numeric src = .ok tape) (active : tape.any (·.1 == 21)) :
    edit src = .ok src := by simp [edit,original,active,bind,Except.bind,pure,Except.pure]

/-- Independent source conditions suffice for the actual file operation and its new readings. -/
theorem from_source (o : Removal.Original src true) (read : numeric src = .ok o.rows)
    (missing : o.rows.any (·.1 == 21) = false) (payment : retained? o = some held) (paid : granted o held) :
    edit src = .ok (output o) := by
  simp [edit,change,read,missing,o.selected,payment,paid,bind,Except.bind,pure,Except.pure]

theorem success_iff : edit src = .ok out ↔
    (∃ rs, numeric src = .ok rs ∧ rs.any (·.1 == 21) ∧ out = src) ∨
    ∃ (o : Removal.Original src true) (areas : List Area), numeric src = .ok o.rows ∧
      o.rows.any (·.1 == 21) = false ∧ retained? o = some areas ∧ granted o areas ∧ out = output o := by
  constructor
  · intro ok
    cases read : numeric src <;> simp only [edit,change,read,bind,Except.bind,pure,Except.pure] at ok
    all_goals repeat' first | split at ok | contradiction
    all_goals grind
  · rintro (⟨rs,e,has,rfl⟩ | ⟨o,areas,e,missing,g,paid,rfl⟩)
    · exact present e has
    · exact from_source o e missing g paid

end ElfTheory.FixedDebug
