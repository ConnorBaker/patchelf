import NamedSectionAssociation
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction OwnerCatalogue

/-- Identify the real indices and kinds from the old associated section reader. -/
private theorem moved_kinds (before : DirectBoundary.Boundary source) :
    ∃ dr pr, before.image.sections.rows[dynamicIndex before]? = some dr ∧ field dr .kind = 6 ∧
      before.image.sections.rows[poolIndex before]? = some pr ∧ field pr .kind = 3 := by
  obtain ⟨dyn,pool,di,dr,_,_,dh,dk,ph,pi,pk,_⟩ := source_associated_facts before
  have poolEq : pool.index = poolIndex before := pi.trans (congrArg (fun r => field r .link) dr)
  exact ⟨dyn.row,pool.row,by simpa only [dynamicIndex,←di] using dh,dk,by simpa only [←poolEq] using ph,pk⟩

private theorem dynsym_row (before : DirectBoundary.Boundary source) (d p : Location)
    (i : Fin before.image.sections.rows.length) (kind : field before.image.sections.rows[i] .kind = 11) :
    placedRow (dynamicIndex before) (poolIndex before) d p (before.image.sections.rows[i],i.val) =
      before.image.sections.rows[i] := by
  obtain ⟨dr,pr,dget,dk,pget,pk⟩ := moved_kinds before
  have distinct {idx : Nat} {r : Section} (get : before.image.sections.rows[idx]? = some r)
      (other : field r .kind ≠ 11) : i.val ≠ idx := by
    rintro rfl
    have same : before.image.sections.rows[i] = r := (List.getElem?_eq_some_iff.mp get).2
    exact other (same ▸ kind)
  simp only [placedRow,distinct dget (by omega),distinct pget (by omega),↓reduceIte]

private theorem filter_cast (h : n = m) (f : Fin n → Bool) (g : Fin m → Bool)
    (keep : ∀ i, g (Fin.cast h i) = f i) :
    (List.finRange m).filter g = ((List.finRange n).filter f).map (Fin.cast h) := by
  subst m
  have eq : g = f := funext keep
  simp [eq]

theorem dynsym_filter_transport (before : DirectBoundary.Boundary source) (d p : Location)
    (index : Fin before.image.sections.rows.length)
    (old : (List.finRange before.image.sections.rows.length).filter (fun i =>
      field before.image.sections.rows[i] .kind == 11 && field before.image.sections.rows[i] .address == address) = [index]) :
    ∃ j : Fin (ownedRows before d p).length,
      (List.finRange (ownedRows before d p).length).filter (fun i =>
        field (ownedRows before d p)[i] .kind == 11 && field (ownedRows before d p)[i] .address == address) = [j] ∧
      j.val = index.val ∧ (ownedRows before d p)[j] = before.image.sections.rows[index] := by
  have len : before.image.sections.rows.length = (ownedRows before d p).length := by simp [ownedRows,placedRows]
  have changed (i : Fin before.image.sections.rows.length) :
      (ownedRows before d p)[Fin.cast len i] =
      placedRow (dynamicIndex before) (poolIndex before) d p (before.image.sections.rows[i],i.val) := by
    exact (List.getElem?_eq_some_iff.mp (get_placedRows (di:=dynamicIndex before) (pi:=poolIndex before)
      (d:=d) (p:=p) before.image.sections.rows i.val i.isLt)).2
  have k : field before.image.sections.rows[index] .kind = 11 := by
    have mem : index ∈ (List.finRange before.image.sections.rows.length).filter (fun i =>
        field before.image.sections.rows[i] .kind == 11 && field before.image.sections.rows[i] .address == address) := old ▸ (by simp)
    exact eq_of_beq (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
  refine ⟨Fin.cast len index,?_,rfl,(changed index).trans (dynsym_row before d p index k)⟩
  rw [filter_cast len _ _ ?_,old]
  · simp
  · intro i
    rw [changed,placed_kind]
    by_cases ki : field before.image.sections.rows[i] .kind = 11
    · rw [dynsym_row before d p i ki]
    · have h : (field before.image.sections.rows[i] .kind == 11) = false := beq_eq_false_iff_ne.mpr ki
      rw [h]
      rfl

private theorem linked_at (old : linkedPool rows row address offset size = .ok linked) :
    linked.index = field row .link ∧ rows[linked.index]? = some linked.row ∧
    field linked.row .kind = 3 ∧ field linked.row .offset = offset ∧ field linked.row .fileSize = size := by
  unfold linkedPool linkedRow at old
  split at old
  · rename_i r get
    simp only [Bind.bind,Except.bind] at old
    unfold require at old
    split at old <;> try contradiction
    cases old
    rename_i accepted
    simp only [Bool.and_eq_true,beq_iff_eq] at accepted
    split at accepted <;> try contradiction
    rename_i cond
    exact ⟨rfl,get,cond.1.1.1,cond.1.2,cond.2⟩
  · contradiction

theorem linked_pool_transport (before : DirectBoundary.Boundary source)
    (sep : UsefulSuccess.noSectionOverlap before.image = true) (res : AssociationResources source sched d p)
    (old : linkedPool before.image.sections.rows row before.image.dynamic.pool.address before.image.dynamic.pool.offset
      before.image.dynamic.pool.size = .ok linked) :
    linkedPool (ownedRows before d p) row p.address p.offset p.size = .ok ⟨linked.index,atLocation linked.row p⟩ := by
  obtain ⟨dyn,pool,di,dr,_,_,dh,dk,ph,pi,pk,_,po,ps,pp,_⟩ := source_associated_facts before
  obtain ⟨linkIndex,linkGet,lk,lo,ls⟩ := linked_at old
  have samePool := nonoverlap_pool_index_of_nonoverlap sep linkGet ph lk pk
    (lo.trans po.symm) (ls.trans ps.symm) (by simpa only [ls,ps] using pp)
  have pi' : pool.index = poolIndex before := pi.trans (congrArg (fun r => field r .link) dr)
  have dp : linked.index ≠ dynamicIndex before := by
    intro h
    have get : before.image.sections.rows[linked.index]? = some dyn.row := by simpa only [h,←di,dynamicIndex] using dh
    have same := Option.some.inj (linkGet.symm.trans get)
    have sameKind := congrArg (fun r => field r .kind) same
    omega
  have pg := List.getElem?_eq_some_iff.mp linkGet
  have held : (ownedRows before d p)[field row .link]? = some (atLocation linked.row p) := by
    rw [←linkIndex,ownedRows,get_placedRows _ _ pg.1,pg.2]
    have picks : linked.index = poolIndex before := samePool.trans pi'
    rw [placedRow,ite_eq_right dp,ite_eq_left picks]
  obtain ⟨pa,poff,psz⟩ := at_coordinates linked.row p res.poolAddress (by have := res.poolPositive; have := res.poolWord; omega) res.poolSize
  have newKind : field (atLocation linked.row p) .kind = 3 := lk
  rw [linkIndex]
  simp [linkedPool,linkedRow,held,newKind,pa,poff,psz,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.NamedSectionTable
