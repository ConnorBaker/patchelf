import PackageVersionRead
import PlacedRelocationRange
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat TypedGapInsertion
open UsefulConstruction GapInsertion VersionWindowReplay RelocationNames

def poolWindow (p : SharedDocument.Location) : Versions.Window := ⟨p.offset,p.size⟩

def movedArea (p : Versions.Window) (a : Areas) : Areas :=
  {a with runtimePool := p, linkedPool := p}

def movedPair (p : Versions.Window) (data : PairRead α) : PairRead α :=
  {data with areas := movedArea p data.areas}

/-- This rehome family already binds both references to the one copied pool.
  Section/runtime selection remains separate from this source representation policy. -/
def copyable
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (a : Areas) : Bool :=
  decide (a.runtimePool = poolOf before.image ∧ a.linkedPool = poolOf before.image ∧
    a.table.offset+a.table.size ≤ src.size) && rehomeSpan c a.table.offset a.table.size

theorem paired_rebase {α : Type} (decode : Decodes α)
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true src before mode path = .ok writes)
    {old : Option Areas} {rows : Option (PairRead α)} (run : readPair decode src before.image.order old = .ok rows)
    (license : old.all (copyable c) = true)
    (decodeShift : ∀ (pool newPool area : Versions.Window) count,
      Texts src (writes.emit src) pool newPool →
      BytesAgree src (writes.emit src) area.offset area.size →
      Replays (decode src before.image.order pool area count)
        (decode (writes.emit src) before.image.order newPool area count)) :
    readPair decode (writes.emit src) before.image.order
      (old.map (movedArea (poolWindow (versionLocations c).2))) =
      .ok (rows.map (movedPair (poolWindow (versionLocations c).2))) := by
  cases old with
  | none => cases run; rfl
  | some a =>
    have chk : copyable c a = true := license
    obtain ⟨⟨rp,lp,fit⟩,cl⟩ := (by simpa only [copyable,Bool.and_eq_true,decide_eq_true_eq] using chk :
      (a.runtimePool = poolOf before.image ∧ a.linkedPool = poolOf before.image ∧
      a.table.offset+a.table.size ≤ src.size) ∧ rehomeSpan c a.table.offset a.table.size = true)
    have raw : BytesAgree src (writes.emit src) a.table.offset a.table.size := by
      intro i lo hi
      have h := emit_span c built fit cl (⟨i-a.table.offset,by omega⟩ : Fin a.table.size)
      simpa only [Nat.add_sub_of_le lo] using h
    have strings := version_texts c built
    unfold readPair at run ⊢
    simp only [Option.map_some,movedArea]
    cases hr : decode src before.image.order a.runtimePool a.table a.count with
    | error e => simp [hr,Bind.bind,Except.bind] at run
    | ok r =>
      cases hl : decode src before.image.order a.linkedPool a.table a.count with
      | error e => simp [hr,hl,Bind.bind,Except.bind] at run
      | ok l =>
        simp [hr,hl,Bind.bind,Except.bind,Pure.pure,Except.pure] at run
        subst rows
        have nr := decodeShift _ (poolWindow (versionLocations c).2) a.table a.count (rp ▸ strings) raw hr
        have nl := decodeShift _ (poolWindow (versionLocations c).2) a.table a.count (lp ▸ strings) raw hl
        have eq := Except.ok.inj (nr.symm.trans nl)
        subst l
        simp [nr,Bind.bind,Except.bind,Pure.pure,Except.pure,movedPair,movedArea]

theorem needs_shift (pool newPool area : Versions.Window)
    (grows : src.size ≤ dst.size) (text : Texts src dst pool newPool)
    (raw : BytesAgree src dst area.offset area.size) :
    Replays (PackageNeed.capture src o pool area count) (PackageNeed.capture dst o newPool area count) :=
  need_decode grows text raw (Nat.le_refl _)

theorem defs_shift (pool newPool area : Versions.Window)
    (grows : src.size ≤ dst.size) (text : Texts src dst pool newPool)
    (raw : BytesAgree src dst area.offset area.size) :
    Replays (PackageDefinition.capture src o pool area count) (PackageDefinition.capture dst o newPool area count) :=
  def_decode grows text raw (Nat.le_refl _)
end ElfDenotation.PackageVersions
