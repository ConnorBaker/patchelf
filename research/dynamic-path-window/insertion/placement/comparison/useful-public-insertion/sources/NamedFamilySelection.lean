import NamedSectionAssociation
import FamilySelectionLaws
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction
open OwnerCatalogue

/-- The elected family keeps its two occurrence identities, section extent, count and pointer.
The registered runtime read may acquire additional backed bytes. -/
def FamilyGrows : Option FamilySelection → Option FamilySelection → Prop
  | none, fresh => fresh = none
  | some old, fresh => ∃ area : SharedFormat.Versions.Window,
      fresh = some {old with runtime := area} ∧ area.offset = old.runtime.offset ∧ old.runtime.size ≤ area.size

private theorem keep_candidates (rule : Rule) (rows : List Section) (names : List Text) :
    candidates rule rows names = candidates rule (placedRows rows di pi d p) names := by
  apply candidates_transport
  have h := (placed_kinds (di := di) (pi := pi) (d := d) (p := p) rows).symm
  simpa only [←List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff] using h

private theorem selected_at (old : selected rule rows names = .ok (some c)) :
    candidates rule rows names = [c.index] ∧ rows[c.index]? = some c.row := by
  unfold selected at old
  split at old
  · split at old <;> cases old
  · split at old <;> try contradiction
    cases old
    exact ⟨by assumption,by assumption⟩
  · contradiction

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

theorem selectFamily_transport (before : DirectBoundary.Boundary source) (s : ProgramSchedule source.size)
    (sep : UsefulSuccess.noSectionOverlap before.image = true) (res : AssociationResources source s d p)
    (rule : Rule) (notDynamic : rule.kind ≠ 6) (notPool : rule.kind ≠ 3)
    (pointer : selector newEntries rule.pointerTag = selector oldEntries rule.pointerTag)
    (extent : selector newEntries rule.extentTag = selector oldEntries rule.extentTag)
    (old : selectFamily rule source oldPs oldEntries before.image.sections.rows before.image.sections.names
      before.image.dynamic.pool.address before.image.dynamic.pool.offset before.image.dynamic.pool.size = .ok selection)
    (mapping : ∀ f, selection = some f → runtimeWindow source oldPs f.address = .ok f.runtime →
      FamilyWindowRealized rule source oldPs (some f) → ∃ area,
        runtimeWindow (s.emit source) newPs f.address = .ok area ∧ area.offset = f.runtime.offset ∧
        f.runtime.size ≤ area.size ∧
        FamilyWindowRealized rule (s.emit source) newPs (some {f with runtime := area})) :
    ∃ result, selectFamily rule (s.emit source) newPs newEntries (ownedRows before d p)
      before.image.sections.names p.address p.offset p.size = .ok result ∧ FamilyGrows selection result := by
  obtain ⟨obs,window⟩ := selectFamily_evidence old
  have cand := keep_candidates (di := dynamicIndex before) (pi := poolIndex before) (d := d) (p := p)
    rule before.image.sections.rows before.image.sections.names
  cases selection with
  | none =>
    obtain ⟨ptr,cnt,absent⟩ := obs
    refine ⟨none,selectFamily_of_observed ⟨pointer.trans ptr,extent.trans cnt,?_⟩ trivial,rfl⟩
    exact (congrArg List.isEmpty cand).symm.trans absent
  | some f =>
    obtain ⟨c,l,ptr,cnt,apos,cpos,chosen,ci,kind,addr,linked,li,runtime,pos,sect⟩ := obs
    obtain ⟨area,rw,off,larger,policy⟩ := mapping f rfl runtime window
    obtain ⟨dyn,pool,di,dr,_,_,dh,dk,ph,pi,pk,_,po,ps,pp,_⟩ := source_associated_facts before
    obtain ⟨candidate,get⟩ := selected_at chosen
    obtain ⟨linkIndex,linkGet,lk,lo,ls⟩ := linked_at linked
    have samePool := nonoverlap_pool_index_of_nonoverlap sep linkGet ph lk pk
      (lo.trans po.symm) (ls.trans ps.symm) (by simpa only [ls,ps] using pp)
    have pi' : pool.index = poolIndex before := pi.trans (congrArg (fun r => field r .link) dr)
    have different {r i} (getR : before.image.sections.rows[i]? = some r) (kindR : rule.kind ≠ field r .kind) :
        c.index ≠ i := by
      intro eq
      have same := Option.some.inj ((eq ▸ get).symm.trans getR)
      exact kindR (kind.symm.trans (congrArg (fun row => field row .kind) same))
    have notD := different dh (dk ▸ notDynamic)
    have notP := different ph (pk ▸ notPool)
    have cg := List.getElem?_eq_some_iff.mp get
    have held : (ownedRows before d p)[c.index]? = some c.row := by
      rw [ownedRows,get_placedRows _ _ cg.1,cg.2]
      simp only [placedRow,←di,←pi',notD,notP,↓reduceIte]
    have sc : selected rule (ownedRows before d p) before.image.sections.names = .ok (some c) := by
      unfold selected
      rw [←cand,candidate]
      simp [held,Pure.pure,Except.pure]
    have dp : pool.index ≠ dyn.index := by
      intro eq
      have row := Option.some.inj ((eq ▸ ph).symm.trans dh)
      exact (by decide : (3:Nat) ≠ 6) (pk.symm.trans ((congrArg (fun row => field row .kind) row).trans dk))
    have pg := List.getElem?_eq_some_iff.mp ph
    have heldPool : (ownedRows before d p)[field c.row .link]? = some (atLocation pool.row p) := by
      rw [←linkIndex,samePool,ownedRows,get_placedRows _ _ pg.1,pg.2]
      simp only [placedRow,←di,←pi',dp,↓reduceIte]
    obtain ⟨paddr,pofs,psz⟩ := at_coordinates pool.row p res.poolAddress
      (by have := res.poolWord; have := res.poolPositive; omega) res.poolSize
    have good : linkedPool (ownedRows before d p) c.row p.address p.offset p.size =
        .ok ⟨field c.row .link,atLocation pool.row p⟩ := by
      have k : field (atLocation pool.row p) .kind = 3 := pk
      simp [linkedPool,linkedRow,heldPool,k,paddr,pofs,psz,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
    refine ⟨some {f with runtime := area},selectFamily_of_observed ?_ policy,area,rfl,off,larger⟩
    exact ⟨c,_,pointer.trans ptr,extent.trans cnt,apos,cpos,sc,ci,kind,addr,good,
      linkIndex.symm.trans li,rw,pos,sect⟩

end ElfDenotation.NamedSectionTable
