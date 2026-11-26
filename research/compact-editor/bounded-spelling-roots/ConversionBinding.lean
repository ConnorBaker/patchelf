import OriginalFitting

namespace ElfTheory.ConversionBinding
open Editor Editor.Header Acquisition Addition
open OriginalFitting (directory)

private theorem retagged (old new : Nat) (rs : List Removal.Row) (h : old ≠ new)
    (absent : NeededRead.values rs new = []) :
    NeededRead.values (rs.map (fun (k,i) => (if k == old then new else k,i))) new = NeededRead.values rs old := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    rcases row with ⟨k,i⟩
    by_cases current : k = new <;> by_cases prior : k = old <;>
      simp_all [NeededRead.values,List.filterMap_map,Function.comp_def] <;> exact ih absent

/-- Original geometry entails re-election after the spelling write and admission of
    the actual row inverse. The requested tag is absent and the other tag has one
    occurrence. No hypothesis runs a reader on the proposed file. -/
theorem binding {s : PathFitting.Slot src name} {o : Removal.Original src}
    (shape : OriginalFitting.Geometry (!force) o s spans va len sons)
    (word : wordFits src held o.root.f.width ((pathSelection force).word o 0) s.index) :
    ∃ fresh : Removal.Original (emit src s.writes),
      Removal.original? (emit src s.writes) = some fresh ∧ fresh.root = o.root ∧
      fresh.rows = o.rows ∧ fresh.lines = o.lines ∧ (emit src s.writes).size = src.size ∧
      (pathSelection force).read fresh = some [[name],[name],[name]] ∧
      (assign src held o.root.f.width ((pathSelection force).word o) fresh.tables 0
       ((pathSelection force).replace (ordered [name] |>.map Sum.inr)
        ((NeededRead.values ((pathSelection force).rows fresh.rows) (pathSelection force).tag).map Sum.inl))).isSome := by
  let file := emit src s.writes
  let ts := List.replicate 3 (s.pool.bytes file)
  obtain ⟨room,frame,size,q,names,idx,_,_⟩ := OriginalFitting.ready shape
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,absent,_⟩ := shape
  simp only [Bool.not_not] at absent
  simp only [View.schedule_eq] at size q names
  have kept (a) (m : a ∈ directory o spans) := OldStorage.emit_keeps src s.writes _ a frame m (room a m)
  have d := (Removal.roots src.size).run.locality src file fun a m => kept a (by simp [OriginalFitting.directory,m])
  have scan : DynamicRows.scan o.root.f (o.root.named.file.bytes file) = .ok o.rows := by
    rw [kept _ (by simp [OriginalFitting.directory])]; exact o.scan
  have pools : (Removal.pools o.root (Removal.key o.rows)).run.run file = .ok ts := by
    cases h : (Removal.pools o.root (Removal.key o.rows)).run.run file <;> simp_all [Except.toOption,file,ts]
  let f : Removal.Original file := ⟨o.root,o.rows,ts,o.lines,
    by rw [show file.size = src.size from size,d]; exact o.directory,scan,pools,names⟩
  have ix : NeededRead.values ((pathSelection force).rows o.rows) (pathSelection force).tag = [s.index] := by
    cases force
    · exact (retagged 15 29 o.rows (by decide) absent).trans idx
    · exact (retagged 29 15 o.rows (by decide) absent).trans idx
  have bounds : s.index < (s.pool.bytes file).size := by
    have h : StringPool.lookup (s.pool.bytes file) s.index = .ok name := by
      have hb := s.bounded
      cases eq : StringPool.lookup (s.pool.bytes file) s.index <;> simp_all [Indirect.spelling,Except.toOption,file]
    have := (StringPool.lookup_wire h).1
    omega
  refine ⟨f,f.selected,rfl,rfl,rfl,size,?_,?_⟩
  · simp [Selection.read,Removal.roleNames,f,ts,file,ix,s.bounded]
  · change (assign src held _ _ ts 0 ((pathSelection force).replace _ ((NeededRead.values _ _).map Sum.inl))).isSome
    rw [ix]
    have single : (pathSelection force).replace ((ordered [name]).map Sum.inr) ([s.index].map Sum.inl) = [.inr name] := by
      cases force <;> rfl
    rw [single]
    apply assign_of_resident
    intro x hx
    simp at hx
    subst x
    refine ⟨s.index,by simpa [ts] using bounds,?_,word⟩
    intro t m
    simpa [ts,file,meaning,List.mem_replicate] using (show Indirect.spelling t s.index = some name from by
      have ht : t = s.pool.bytes file := (List.mem_replicate.mp m).2
      exact ht ▸ s.bounded)

end ElfTheory.ConversionBinding
