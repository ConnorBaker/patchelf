import OwnerCatalogue
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat
open NameOnly.RuntimeCore SectionVersions
set_option backward.isDefEq.respectTransparency false

theorem readNames_of_observations (selected : rows[index]? = some pool)
    (checked : checkPool target pool = .ok ()) (count : names.length = rows.length)
    (texts : ∀ i : Fin rows.length, RoleCore.readText target (field pool .offset)
      (field pool .fileSize) (field rows[i.val] .name) = .ok (names.get ⟨i.val,by omega⟩)) :
    readNames target rows index = .ok (pool,names) := by
  unfold readNames
  rw [selected]
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,checked]
  have actual : rows.mapM (fun row => RoleCore.readText target (field pool .offset)
      (field pool .fileSize) (field row .name)) = .ok names := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨count.symm,?_⟩
    intro i rowBound nameBound
    simpa only [List.get_eq_getElem] using texts ⟨i,rowBound⟩
  rw [actual]

theorem readTable_of_observations (rowRead : readSections target order h = .ok rows)
    (nameRead : readNames target rows h.shstrndx.val = .ok (pool,names)) :
    ∃ table : Table target order h, readTable target order h = .ok table ∧
      table.rows = rows ∧ table.namesPool = pool ∧ table.names = names := by
  have attached {α : Type} {action : Except String α} {value : α}
      (success : action = .ok value) : MonadAttach.attach action = .ok ⟨value,success⟩ := by
    subst action
    rfl
  refine ⟨⟨rows,rowRead,pool,names,nameRead⟩,?_,rfl,rfl,rfl⟩
  unfold readTable
  rw [attached rowRead]
  simp only [Bind.bind,Except.bind]
  rw [attached nameRead]
  rfl


theorem candidates_transport (rule : OwnerCatalogue.Rule) (before after : List Section)
    (names : List RoleCore.Text)
    (kinds : List.Forall₂ (fun old fresh => field old .kind = field fresh .kind) before after) :
    OwnerCatalogue.candidates rule before names = OwnerCatalogue.candidates rule after names := by
  have projected : before.map (fun row => field row .kind) = after.map (fun row => field row .kind) := by
    have mapped : List.Forall₂ Eq (before.map (fun row => field row .kind))
        (after.map (fun row => field row .kind)) := by
      simpa only [List.forall₂_map_left_iff,List.forall₂_map_right_iff] using kinds
    simpa only [List.forall₂_eq_eq_eq] using mapped
  cases typed : rule.typed with
  | false => simp only [OwnerCatalogue.candidates,typed,Bool.false_eq_true,↓reduceIte,
      Editor.namedIndices,kinds.length_eq]
  | true =>
    have factor (rows : List Section) :
        ((((rows.map fun row => field row .kind).zip names).zipIdx.filter
          (fun ((kind,name),_) => kind == rule.kind || name.val == rule.name.toUTF8.data.toList)).map Prod.snd) =
          OwnerCatalogue.candidates rule rows names := by
      simp only [OwnerCatalogue.candidates,typed,↓reduceIte,List.zip_map_left,List.zipIdx_map,
        List.filter_map,List.map_map]
      rfl
    rw [← factor before,← factor after,projected]

end ElfDenotation.UsefulConstruction
