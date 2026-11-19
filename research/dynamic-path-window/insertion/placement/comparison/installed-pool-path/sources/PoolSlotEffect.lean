import PoolSlotDomain
import DirectSlotEffect
import PathOrderProjection
namespace ElfDenotation.PoolSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction StrippedRemoval DirectSlot RequestedEffects DirectSpecification
open PathOrderProjection

structure Effect (p : Plan src text) (mode : PathMode) (target : Buffer) : Prop where
  runtime : runtimeEntries target=.ok (entriesMeaning p.before.image ++ [pathEntry mode text])
  linkingView : sectionRows target=.ok (p.before.image.dynamic.rows ++
    [row mode ((0,p.code.index,⟨⟩) : NameOnly.RuntimeCore.Dynamic)])
  request : observe (entriesMeaning p.before.image ++ [pathEntry mode text])=
    observe (pathMeaning (some (mode,text)) (entriesMeaning p.before.image))
  retained : ∀ r ∈ guardRanges p.before p.slots.got.got, ∀ j : Fin r.2, target.byte (r.1+j.val)=src.byte (r.1+j.val)

theorem emit_effect (p : Plan src text) (mode : PathMode) : Effect p mode (emit p.before mode p.code.index) := by
  let first : NameOnly.RuntimeCore.Dynamic := (0,p.code.index,⟨⟩)
  have g := p.slots.room
  have bytes (r : Nat×Nat) (mem : r ∈ guardRanges p.before p.slots.got.got)
      (i : Nat) (lo : r.1≤i) (hi : i<r.1+r.2) :
      (emit p.before mode p.code.index).byte i=src.byte i := by
    apply fillOutside (fits p.before)
    rcases g.clear r mem with empty|left|right <;> omega
  have both := interpretAt p.before mode first p.slots.next p.code.denotes g.following g.zero g.pt g.sh (fits p.before) bytes
  refine ⟨both.1,both.2,?_,fun r m j => bytes r m _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _)⟩
  have absent : ∀ e ∈ entriesMeaning p.before.image, PathOrderProjection.isPath e=false := by
    intro e member
    obtain ⟨old,inside,rfl⟩ := List.mem_map.mp member
    have ids := (entries_sound (NeededSourceFacts.source_entries p.before)).1
    have hit : old.row ∈ p.before.image.dynamic.rows := ids ▸ List.mem_map_of_mem inside
    have no := g.pathless old.row hit
    simp [PathOrderProjection.isPath,entryMeaning,no.1,no.2]
  simpa using (restore_position mode text (entriesMeaning p.before.image) [] (by simpa using absent)).symm

/-- The same executable source selection supplies the certified bytes. -/
def certified (src : Buffer) (mode : PathMode) (text : Text) :
    Except String {dst : Buffer // ∃ p, prepare src text=.ok p ∧ run src mode text=.ok dst ∧ Effect p mode dst} := do
  let ⟨p,prepared⟩ ← MonadAttach.attach (prepare src text)
  have actual : prepare src text = .ok p := prepared
  return ⟨emit p.before mode p.code.index,p,actual,by simp [run,actual,Except.map],emit_effect p mode⟩

theorem certified_useful (source : DirectBoundary.readBoundary src=.ok before) (g : Room before next got)
    (i : Fin (256^8)) (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size i.val=.ok text)
    (mode : PathMode) : ∃ accepted, certified src mode text=.ok accepted := by
  obtain ⟨p,prepared⟩ := prepare_success source g i name
  have attached : MonadAttach.attach (prepare src text)=.ok ⟨p,prepared⟩ := by
    generalize hx : prepare src text = act at *
    cases prepared
    rfl
  simp only [certified,attached,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩
end ElfDenotation.PoolSlot
