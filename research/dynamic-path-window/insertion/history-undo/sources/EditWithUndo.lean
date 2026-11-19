import UsefulInsertion
namespace ElfDenotation.CheckedGapInsertion
open Growth LocalRoles RoleCore
/-- Algebraic undo of a certified insertion, distinct from standalone path deletion. -/
theorem Effect.undo_insertion (forward : Effect before mid (some (mode,path)) watch)
    (absent : ((entries before.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true) :
    Effect mid before none watch := by
  obtain ⟨old,new,readOld,readNew,same⟩ := forward
  refine ⟨new,old,readNew,readOld,?_⟩
  rw [same]
  change old.val = {old.val with ordered := (DirectSpecification.pathMeaning none (DirectSpecification.pathMeaning (some (mode,path)) old.val.ordered))}
  rw [InsertionInverse.remove_insert mode path old.val.ordered (by simpa only [old.property.1] using absent)]

end ElfDenotation.CheckedGapInsertion
namespace ElfDenotation.TypedGapInsertion
open Growth LocalRoles RoleCore DirectBoundary CheckedGapInsertion
open GapInsertion

/-- History-aware undo; the second returned buffer is the saved original, not a None editor. -/
def editWithUndo (source : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String {out : Buffer × Buffer // ∃ (before : Boundary source)
      (mid : Boundary out.1) (watch : InsertionContext.Watch),
      readBoundary source = .ok before ∧ InsertionContext.watch source before = .ok watch ∧
      readBoundary out.1 = .ok mid ∧ Effect before mid (some (mode,path)) watch ∧
      Effect mid before none watch ∧ out.2 = source} := do
  let before ← MonadAttach.attach (readBoundary source)
  if absent : ((entries before.val.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true then
    let first ← realize source (some (mode,path))
    return ⟨(first.val,source),by
      obtain ⟨old,mid,watch,readOld,elected,readMid,forward⟩ := first.property
      have same : old = before.val := Except.ok.inj (readOld.symm.trans before.property)
      subst old
      exact ⟨before.val,mid,watch,readOld,elected,readMid,forward,
        forward.undo_insertion absent,rfl⟩⟩
  else throw "history undo source must have no selected path"

theorem entries_absent (before : Boundary source)
    (absent : before.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29) = true) :
    ((entries before.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true := by
  apply List.all_eq_true.mpr
  intro e member
  unfold entries at member
  obtain ⟨v,vMember,rfl⟩ := List.mem_map.mp member
  obtain ⟨entry,entryMember,rfl⟩ := List.mem_map.mp vMember
  have h := List.all_eq_true.mp absent entry.row (NeededSourceFacts.entry_rows before ▸ List.mem_map_of_mem entryMember)
  dsimp only [DirectSpecification.entryMeaning]
  by_cases tag : (entry.row.1.val == 6 || entry.row.1.val == 0x6ffffef5) = true <;>
    simpa [tag] using h

private theorem ok_bind (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

private theorem attached_ok {x : Except ε α} {a : α} (h : x = .ok a) :
    MonadAttach.attach x = .ok ⟨a,h⟩ := by subst x; rfl

theorem editWithUndo_useful
    (placement : sourcePlacement? true source before mode path rx rw relro dyn ri wi li di sym got ss ps = true)
    (watch : InsertionContext.Watch)
    (useful : UsefulInsertion (sourcePlacement_iff.mp placement) watch) :
    ∃ result, editWithUndo source mode path = .ok result := by
  obtain ⟨first,success⟩ := realize_useful placement watch useful
  have absent := entries_absent before (sourcePlacement_iff.mp placement).absent
  unfold editWithUndo
  rw [attached_ok before.readback]
  simp only [ok_bind, absent,↓reduceDIte,success]
  exact ⟨_,rfl⟩
end ElfDenotation.TypedGapInsertion
