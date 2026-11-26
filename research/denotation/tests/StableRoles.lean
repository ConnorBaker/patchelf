import ElfTheory.PathFitting

namespace ElfTheory.StableRoles
open Editor Editor.Header NeededRead

/-- The original spelling's bytes through NUL suffice even when other parts
    of the same elected pool change. -/
theorem retained {a : Area} {i : Nat} {src out name : ByteArray}
    (old : Indirect.spelling (a.bytes src) i = some name)
    (kept : (Area.mk (a.pos+i) (name.size+1)).bytes out = (Area.mk (a.pos+i) (name.size+1)).bytes src) :
    Indirect.spelling (a.bytes out) i = some name := by
  obtain ⟨physical,fit⟩ := Indirect.spelling_extract_iff.mp old
  let cell : Area := ⟨a.pos+i,name.size+1⟩
  have localRead : Indirect.spelling (cell.bytes src) 0 = some name := Indirect.spelling_extract_iff.mpr (by simp [cell,physical])
  rw [← kept] at localRead
  exact Indirect.spelling_extract_iff.mpr ⟨by simpa [cell] using (Indirect.spelling_extract_iff.mp localRead).1,fit⟩

/-- Lift the original through-NUL footprints to the three elected co-origin
    name views. The caller identifies each original pool with this area. -/
theorem triple (s : PathFitting.Slot src name) (tag : Nat) (rows : List Dynamic.WordRow)
    (before : Removal.roleNames tag (List.replicate 3 (s.pool.bytes src)) rows = some ns)
    (held : ∀ i ∈ NeededRead.values rows tag, ∀ n, Indirect.spelling (s.pool.bytes src) i = some n →
      Area.mk (s.pool.pos+i) (n.size+1) ∈ s.keep) :
    Removal.roleNames tag (List.replicate 3 (s.pool.bytes (emit src s.writes))) rows = some ns := by
  cases old : (NeededRead.values rows tag).mapM (Indirect.spelling (s.pool.bytes src)) with
  | none => simp [Removal.roleNames,List.replicate_succ,old] at before
  | some names =>
    have fresh := Removal.mapM_image (op := id) old fun i m n h =>
      retained h (s.keeps _ (held i m n h) (StringPool.lookup_wire (Indirect.spelling_extract_iff.mp h).1).1)
    simp only [List.map_id] at fresh
    simpa [Removal.roleNames,List.replicate_succ,fresh] using
      (by simpa [Removal.roleNames,List.replicate_succ,old] using before : [names,names,names] = ns)

private theorem value_congr {g f : Nat → UInt8} (pos n : Nat)
    (same : ∀ j < n, g (pos+j) = f (pos+j)) : Word.valueAt g pos n = Word.valueAt f pos n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    simp only [Word.valueAt]
    rw [show g pos = f pos by simpa using same 0 (by omega),
      ih (pos+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_comm 1 j] using same (j+1) (by omega))]

/-- Word-width-independent transport, including truncated words on same-size files. -/
private theorem word {src out : ByteArray} {a : Area} (size : out.size = src.size)
    (kept : a.bytes out = a.bytes src) :
    Word.readAt out a.pos a.len = Word.readAt src a.pos a.len := by
  unfold Word.readAt
  rw [size]
  split <;> try rfl
  congr 1
  apply value_congr
  intro j hj
  have s : a.pos+j < src.size := by omega
  have t : a.pos+j < out.size := by omega
  have same := (ByteArray.extract_eq_extract_iff_getElem (as := out) (bs := src) (by simpa [size] using ‹a.pos+a.len ≤ src.size›) ‹a.pos+a.len ≤ src.size›).mp kept j (by omega)
  simpa [s,t] using same

/-- All hypotheses are expressed on the original file and the elected slot.
    Other roles may use independent pools, shorter bounds, and different word widths. -/
theorem reads (s : PathFitting.Slot src name) (pick : Role → ByteArray → Bool) (l : Layout)
    (elected : VersionOwners.route src = some l) (before : VersionOwners.observe src = some xs)
    (routing : ∀ a ∈ l.frame, a ∈ s.keep ∧ a.stop ≤ src.size)
    (enrolled : ∀ r ∈ l.refs, r.word ∈ s.keep ∧ ∀ i old,
      Word.readAt src r.word.pos r.word.len = some i → Indirect.spelling (r.pool.bytes src) i = some old →
      if pick r.role old then r.pool.pos+i = s.pos else Area.mk (r.pool.pos+i) (old.size+1) ∈ s.keep) :
    VersionOwners.observe (emit src s.writes) =
      some (xs.map fun (k,x) => (k,if pick k x then name else x)) := by
  let out := emit src s.writes
  have room := (StringPool.lookup_wire (Indirect.spelling_extract_iff.mp s.oldName).1).1
  have size : out.size = src.size := by
    simp [out,PathFitting.Slot.writes,PathFitting.Slot.pos,emit,ByteArray.copySlice_eq_append,ByteArray.size_extract]
    omega
  have fresh : VersionOwners.route out = some l :=
    routeWith_stable elected size fun a h => s.keeps a (routing a h).1 (routing a h).2
  change (VersionOwners.route src).bind (fun l => l.refs.mapM (VersionOwners.observeRef src)) = some xs at before
  rw [elected] at before
  change (VersionOwners.route out).bind (fun l => l.refs.mapM (VersionOwners.observeRef out)) = _
  rw [fresh]
  simp only [Option.bind_some] at before ⊢
  apply Removal.mapM_image before
  intro r hr y initial
  change (r.name src).map (r.role,·) = some y at initial
  obtain ⟨old,rname,rfl⟩ := Option.map_eq_some_iff.mp initial
  change (Word.readAt src r.word.pos r.word.len).bind (Indirect.spelling (r.pool.bytes src)) = some old at rname
  obtain ⟨i,index,oldName⟩ := Option.bind_eq_some_iff.mp rname
  have bounds := (routeWith_bounds elected).2.2 r hr
  have index' := (word size (s.keeps _ (enrolled r hr).1 bounds.1)).trans index
  have cell := (enrolled r hr).2 i old index oldName
  have ⟨physical,fit⟩ := Indirect.spelling_extract_iff.mp oldName
  change ((Word.readAt out r.word.pos r.word.len).bind (Indirect.spelling (r.pool.bytes out))).map _ = _
  rw [index']; simp only [Option.bind_some]
  by_cases asked : pick r.role old = true
  · simp only [ite_eq_left asked] at cell ⊢
    have prior := (Indirect.spelling_extract_iff.mp s.oldName).1
    rw [cell] at physical
    have same := congrArg ByteArray.size (Except.ok.inj (physical.symm.trans prior))
    have next : Indirect.spelling (r.pool.bytes out) i = some name := Indirect.spelling_extract_iff.mpr
      ⟨cell ▸ s.meaning.1,by rcases s.fits with h | h <;> omega⟩
    simp [next]
  · simp only [ite_eq_right asked] at cell ⊢
    have within := bounds.2
    have next := retained oldName (s.keeps _ cell (by simp [Area.stop] at within ⊢; omega))
    simp [out,next]

end ElfTheory.StableRoles
