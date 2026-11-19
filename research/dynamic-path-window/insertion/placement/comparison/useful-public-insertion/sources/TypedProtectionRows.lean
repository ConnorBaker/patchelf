import TypedActionGeometry
namespace ElfDenotation.GapProgramAction
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument GapInsertion GapLoadGeometry

private theorem word_ok (h : n < 256^8) : word n = .ok ⟨n,h⟩ := by
  unfold word boundedWord
  rw [dite_eq_left h]
  rfl

theorem row_permissions (h : row rx rw relro ri wi li di poolSize dynSize backing i p = .ok t) :
    t.kind = p.kind ∧ t.flags = p.flags := by
  unfold row at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  repeat' first | split at h | cases h
  all_goals exact ⟨rfl,rfl⟩

theorem relro_view (h : row rx rw relro ri wi li di poolSize dynSize backing li relro = .ok t)
    (distinct : li ≠ di) (fit : relro.memorySize.val+backing < 256^8) :
    t.address.val = relro.address.val-backing ∧ t.memorySize.val = relro.memorySize.val+backing := by
  have below (w : Word .elf64) : w.val-backing < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) w.isLt
  simp only [row,beq_iff_eq,distinct,beq_self_eq_true,↓reduceIte,word_ok (below _),word_ok fit,
    Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  repeat' first | split at h | cases h
  exact ⟨rfl,rfl⟩

theorem selected_relation {xs : List Program} {ys : List Program} {R : (Program×Nat) → Program → Prop}
    (related : List.Forall₂ (fun item actual => actual.kind = item.1.kind ∧ R item actual) xs.zipIdx ys)
    (selected : xs.zipIdx.filter (fun x => x.1.kind.val == kind) = [(old,index)]) :
    ∃ chosen, ys.filter (fun p => p.kind.val == kind) = [chosen] ∧ R (old,index) chosen := by
  have filtered := List.rel_filter (p := fun x => x.1.kind.val == kind) (q := fun p => p.kind.val == kind)
    (fun _ _ h => by simp only [h.1]) related
  rw [selected] at filtered
  obtain ⟨chosen,equation⟩ := List.length_eq_one_iff.mp (by simpa using filtered.length_eq.symm)
  rw [equation] at filtered
  exact ⟨chosen,equation,(List.forall₂_cons.mp filtered).1.2⟩

theorem action_relro
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : rows rx rw relro ri wi li di (requestedPoolSize before mode path) (requestedDynamicSize before mode path)
      (sourceBacking true source before mode path rw relro wi li) before.image.programs = .ok programs) :
    ∃ actual, programs.filter (fun p => p.kind.val == 0x6474e552) = [actual] ∧
      actual.address.val = relro.address.val-sourceBacking true source before mode path rw relro wi li ∧
      actual.memorySize.val = relro.memorySize.val+sourceBacking true source before mode path rw relro wi li := by
  have rm := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 0x6474e552) c.relroSelected
  have dm := GapSourceGeometry.selected_mem (test := fun p => p.kind.val == 2) c.dynamicSelected
  have distinct : li ≠ di := by
    intro eq
    have same := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp rm.1).symm.trans
      (eq ▸ List.mk_mem_zipIdx_iff_getElem?.mp dm.1))
    have rkind : relro.kind.val = 0x6474e552 := by simpa using rm.2
    have dkind : dyn.kind.val = 2 := by simpa using dm.2
    have := congrArg (fun p : Program => p.kind.val) same
    omega
  have fit : relro.memorySize.val+sourceBacking true source before mode path rw relro wi li < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*li+40,_) (by simp [patchesWithBacking])).1
  have related := List.mapM_eq_ok_iff_forall₂.mp action
  have selected := selected_relation (R := fun item t =>
    row rx rw relro ri wi li di (requestedPoolSize before mode path) (requestedDynamicSize before mode path)
      (sourceBacking true source before mode path rw relro wi li) item.2 item.1 = .ok t)
    (related.imp (fun _ _ h => ⟨(row_permissions h).1,h⟩)) c.relroSelected
  obtain ⟨actual,selected,computed⟩ := selected
  exact ⟨actual,selected,relro_view computed distinct fit⟩
end ElfDenotation.GapProgramAction
