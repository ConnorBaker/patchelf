import NameOnlyRuntimeCore

namespace ElfDenotation.SharedLoadGeometry

open Growth Growth.FormatSpec NameOnly.RuntimeCore



def grown (ps : List Program) (load : Fin ps.length) (size : Fin (256^8)) : Program :=
  {ps[load.val] with fileSize := size,memorySize := size}
def programs (ps : List Program) (load : Fin ps.length) (size : Fin (256^8)) : List Program :=
  ps.set load.val (grown ps load size)

def candidate (address width : Nat) (row : Program) : Bool :=
  row.kind.val == 1 && row.address.val ≤ address && address+width ≤ row.address.val+row.fileSize.val

def mappingOffsets (ps : List Program) (address width : Nat) : List Nat :=
  ((ps.filter (candidate address width)).map fun (row : Program) => row.offset.val+(address-row.address.val))

def uniqueOffset : List Nat → Check Nat
  | [offset] => .ok offset
  | _ => .error "virtual range has no unique file-backed LOAD mapping"

theorem mapped_offsets (ps : List Program) (address width : Nat) :
    mapped (segments ps) address width = uniqueOffset (mappingOffsets ps address width) := by
  unfold mapped segments mappingOffsets
  rw [List.filter_toArray, List.filter_map]
  change (do
    let candidates := ((ps.filter (candidate address width)).map fun (row : Program) =>
      (⟨row.kind.val,row.flags.val,row.offset.val,row.address.val,row.fileSize.val,row.memorySize.val⟩ : Segment)).toArray
    require (candidates.size == 1) "virtual range has no unique file-backed LOAD mapping"
    let s := candidates[0]!
    return s.fileOffset+(address-s.virtualAddress)) = _
  generalize ps.filter (candidate address width) = xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [require, uniqueOffset]; rfl

theorem map_filter_set_eq {α β : Type} (xs : List α) (i : Fin xs.length)
    (fresh : α) (pred : α → Bool) (f : α → β)
    (samePred : pred fresh = pred xs[i.val]) (sameVal : f fresh = f xs[i.val]) :
    ((xs.set i.val fresh).filter pred).map f = (xs.filter pred).map f := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      simp only [List.set_cons_zero,List.getElem_cons_zero] at *
      simp only [List.filter_cons, samePred]
      split <;> simp_all
    | succ i =>
      have smaller : i < xs.length := by simpa using hi
      have tail := ih ⟨i,smaller⟩ samePred sameVal
      simp only [List.set_cons_succ,List.filter_cons]
      split <;> simp_all

theorem mapped_has_candidate (ps : List Program) {address width offset : Nat}
    (success : mapped (segments ps) address width = .ok offset) :
    ∃ row ∈ ps, candidate address width row = true := by
  rw [mapped_offsets] at success
  have nonempty : mappingOffsets ps address width ≠ [] := by
    intro empty
    rw [empty] at success
    cases success
  obtain ⟨x,member⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨row,filtered,_⟩ := List.mem_map.mp member
  exact ⟨row,(List.mem_filter.mp filtered).1,(List.mem_filter.mp filtered).2⟩

theorem filter_set_singleton {α : Type} (xs : List α) (i : Fin xs.length)
    (fresh : α) (pred : α → Bool) (selected : pred fresh = true)
    (excluded : ∀ x ∈ xs, pred x = false) :
    (xs.set i.val fresh).filter pred = [fresh] := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    have noX := excluded x (by simp)
    have noXs : ∀ x ∈ xs, pred x = false := fun y hy => excluded y (by simp [hy])
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      have empty : xs.filter pred = [] := List.filter_eq_nil_iff.mpr (by simpa using noXs)
      simp [selected,empty]
    | succ i =>
      have smaller : i < xs.length := by simpa using hi
      simpa [noX] using ih ⟨i,smaller⟩ noXs

theorem filter_set_false {α : Type} (xs : List α) (i : Fin xs.length)
    (fresh : α) (pred : α → Bool) (freshFalse : pred fresh = false)
    (oldFalse : pred xs[i.val] = false) :
    (xs.set i.val fresh).filter pred = xs.filter pred := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      have oldX : pred x = false := oldFalse
      simp [freshFalse,oldX]
    | succ i =>
      have smaller : i < xs.length := by simpa using hi
      have tail := ih ⟨i,smaller⟩ oldFalse
      simp only [List.set_cons_succ,List.filter_cons]
      split <;> simp_all

theorem attach_ok (result : Except error α) {value : α} (success : result = .ok value) :
    MonadAttach.attach result = .ok ⟨value,success⟩ := by
  cases result with
  | error e => cases success
  | ok x => cases success; rfl

theorem mapExtent_complete (extent : Extent source ps) :
    mapExtent source ps extent.address extent.size = .ok extent := by
  unfold mapExtent
  rw [dite_eq_left extent.noWrap]
  have attached : MonadAttach.attach (mapped (segments ps) extent.address extent.size) =
      .ok ⟨extent.offset,extent.mapping⟩ := attach_ok _ extent.mapping
  rw [attached]
  simp only [bind,Except.bind,dite_eq_left extent.fits]
  rfl

theorem fileEnd_bound (ps : List Program) (load : Fin ps.length)
    (fileLeMemory : ∀ row ∈ ps, row.kind.val = 1 → row.fileSize.val ≤ row.memorySize.val)
    (lastMemory : ∀ row ∈ ps, row.kind.val = 1 →
      row.address.val+row.memorySize.val ≤ ps[load.val].address.val+ps[load.val].memorySize.val)
    (noBSS : ps[load.val].fileSize.val = ps[load.val].memorySize.val) :
    ∀ row ∈ ps, row.kind.val = 1 →
      row.address.val+row.fileSize.val ≤ ps[load.val].address.val+ps[load.val].fileSize.val := by
  intro row member tag
  have numeric := fileLeMemory row member tag
  have last := lastMemory row member tag
  omega

theorem old_range_bound (ps : List Program) (load : Fin ps.length)
    (endBound : ∀ row ∈ ps, row.kind.val = 1 →
      row.address.val+row.fileSize.val ≤ ps[load.val].address.val+ps[load.val].fileSize.val)
    {address width offset : Nat} (success : mapped (segments ps) address width = .ok offset) :
    address+width ≤ ps[load.val].address.val+ps[load.val].fileSize.val := by
  obtain ⟨row,member,selected⟩ := mapped_has_candidate _ success
  have facts : row.kind.val = 1 ∧ row.address.val ≤ address ∧
      address+width ≤ row.address.val+row.fileSize.val := by
    simpa [candidate, Bool.and_eq_true, and_assoc] using selected
  have last := endBound row member facts.1
  omega

theorem mapped_transport (ps : List Program) (load : Fin ps.length)
    (endBound : ∀ row ∈ ps, row.kind.val = 1 →
      row.address.val+row.fileSize.val ≤ ps[load.val].address.val+ps[load.val].fileSize.val)
    (fresh : Program)
    (frame : {fresh with fileSize := ps[load.val].fileSize,memorySize := ps[load.val].memorySize} = ps[load.val])
    (fileLE : ps[load.val].fileSize.val ≤ fresh.fileSize.val) {address width offset : Nat}
    (success : mapped (segments ps) address width = .ok offset) :
    mapped (segments (ps.set load.val fresh)) address width = .ok offset := by
  have bound := old_range_bound ps load endBound success
  have kind : fresh.kind = ps[load.val].kind := by
    have projected := congrArg (fun row : Program => row.kind) frame
    exact projected
  have addressEq : fresh.address = ps[load.val].address := by
    have projected := congrArg (fun row : Program => row.address) frame
    exact projected
  have offsetEq : fresh.offset = ps[load.val].offset := by
    have projected := congrArg (fun row : Program => row.offset) frame
    exact projected
  have samePred : candidate address width fresh = candidate address width ps[load.val] := by
    simp only [candidate,kind,addressEq]
    apply congrArg (fun b => ps[load.val].kind.val == 1 && decide (ps[load.val].address.val ≤ address) && b)
    have newbound : address+width ≤ ps[load.val].address.val+fresh.fileSize.val := by omega
    simp [bound,newbound]
  rw [mapped_offsets,mappingOffsets,
    map_filter_set_eq ps load fresh (candidate address width)
      (fun row => row.offset.val+(address-row.address.val)) samePred
      (by rw [offsetEq,addressEq])]
  exact (mapped_offsets _ _ _).symm.trans success

theorem old_mapped (ps : List Program) (load : Fin ps.length) (size : Fin (256^8))
    (endBound : ∀ row ∈ ps, row.kind.val = 1 →
      row.address.val+row.fileSize.val ≤ ps[load.val].address.val+ps[load.val].fileSize.val)
    (extension : ps[load.val].fileSize.val ≤ size.val) {address width offset : Nat}
    (success : mapped (segments ps) address width = .ok offset) :
    mapped (segments (programs ps load size)) address width = .ok offset :=
  mapped_transport ps load endBound (grown ps load size) rfl extension success

theorem positive_subrange_candidates (ps : List Program) (load : Fin ps.length)
    (size : Fin (256^8)) (loadTag : ps[load.val].kind.val = 1)
    (fileLeMemory : ∀ row ∈ ps, row.kind.val = 1 → row.fileSize.val ≤ row.memorySize.val)
    {address width : Nat}
    (afterOld : ∀ row ∈ ps, row.kind.val = 1 → row.address.val+row.memorySize.val ≤ address)
    (positive : 0 < width) (low : ps[load.val].address.val ≤ address)
    (covered : address+width ≤ ps[load.val].address.val+size.val) :
    (programs ps load size).filter (candidate address width) = [grown ps load size] := by
  have selected : candidate address width (grown ps load size) = true := by
    simp only [candidate,grown,loadTag,beq_self_eq_true,Bool.true_and,Bool.and_eq_true]
    exact ⟨decide_eq_true low,decide_eq_true covered⟩
  have excluded : ∀ row ∈ ps, candidate address width row = false := by
    intro row member
    apply Bool.eq_false_iff.mpr
    intro active
    have facts : row.kind.val = 1 ∧ row.address.val ≤ address ∧
        address+width ≤ row.address.val+row.fileSize.val := by
      simpa [candidate,Bool.and_eq_true,and_assoc] using active
    have numeric := fileLeMemory row member facts.1
    have last := afterOld row member facts.1
    omega
  exact filter_set_singleton ps load (grown ps load size) (candidate address width) selected excluded

theorem positive_subrange_mapped (ps : List Program) (load : Fin ps.length)
    (size : Fin (256^8)) (loadTag : ps[load.val].kind.val = 1)
    (fileLeMemory : ∀ row ∈ ps, row.kind.val = 1 → row.fileSize.val ≤ row.memorySize.val)
    {address width : Nat}
    (afterOld : ∀ row ∈ ps, row.kind.val = 1 → row.address.val+row.memorySize.val ≤ address)
    (positive : 0 < width) (low : ps[load.val].address.val ≤ address)
    (covered : address+width ≤ ps[load.val].address.val+size.val) :
    mapped (segments (programs ps load size)) address width =
      .ok (ps[load.val].offset.val+(address-ps[load.val].address.val)) := by
  rw [mapped_offsets,mappingOffsets,positive_subrange_candidates ps load size loadTag fileLeMemory afterOld positive low covered]
  rfl

end ElfDenotation.SharedLoadGeometry
