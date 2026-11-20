import EagerPlacedCell
import EagerScheduleData
import PlacedVersionElection
namespace ElfDenotation.EagerPlaced
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles EagerVersym
open TypedGapInsertion UsefulConstruction GapInsertion SharedDocument LocalRoles NamedSectionTable RelocationNames
open PackageVersions RuntimeSymbolBindings

def cell (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps)
    (base : Nat) (r : Row .rela) : Bool :=
  let addr := base+2*r.rawSymbol.toNat
  match atOffset before.image.programs src.size addr with
  | .error _ => false
  | .ok off =>
    atOffset (ContextReads.sourcePrograms c) src.size addr == .ok off &&
    rehomeSpan c off 2 &&
    decide (RuntimeTrailingRemoval.Apart off 2 (versionLocations c).1.offset
      (requestedDynamicSize before .runpath text - 16))

def permitted (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps)
    (q : Except String Queries) : Bool :=
  match q with
  | .error _ => false
  | .ok none => true
  | .ok (some (base,main,plt)) => (main++plt).all (cell c base)

def admitted (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps) : Bool :=
  match geometry src with
  | .error _ => false
  | .ok g => permitted c (scheduleOf (RuntimeSymbolBindings.ofBoundary before) g)

theorem cell_reads
    (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps)
    (shape : scheduleWithReuse true src before .runpath text = .ok w)
    (good : cell c base r = true)
    (fr : SymbolRunpathChoice.Framed (w.emit src) dst writes)
    (budget : ∀ z ∈ writes, (versionLocations c).1.offset ≤ z.1 ∧
      z.1+z.2 ≤ (versionLocations c).1.offset+(requestedDynamicSize before .runpath text-16)) :
    ∃ val, readVersion src before.image.order before.image.programs base r = .ok val ∧
      readVersion (w.emit src) before.image.order (ContextReads.sourcePrograms c) base r = .ok val ∧
      readVersion dst before.image.order (ContextReads.sourcePrograms c) base r = .ok val := by
  unfold cell at good
  cases h : atOffset before.image.programs src.size (base+2*r.rawSymbol.toNat) with
  | error e => simp [h] at good
  | ok off =>
    simp only [h,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    obtain ⟨⟨maps,support⟩,apart⟩ := good
    obtain ⟨fit,_⟩ := read_at src before.image.order before.image.programs base r h
    have sz : (w.emit src).size = src.size := by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
    have emitted := emit_span c shape fit support
    have target : atOffset (ContextReads.sourcePrograms c) (w.emit src).size (base+2*r.rawSymbol.toNat) = .ok off := sz ▸ maps
    obtain ⟨val,old,mid⟩ := read_pair (order:=before.image.order) h target emitted
    have endmap : atOffset (ContextReads.sourcePrograms c) dst.size (base+2*r.rawSymbol.toNat) = .ok off := fr.1 ▸ target
    obtain ⟨v',again,final⟩ := read_pair (order:=before.image.order) target endmap (by
      intro i
      apply fr.2
      intro z member
      obtain ⟨lo,hi⟩ := budget z member
      change off+2 ≤ (versionLocations c).1.offset ∨ (versionLocations c).1.offset+(requestedDynamicSize before .runpath text-16) ≤ off at apart
      have bi := i.isLt
      rcases apart with left|right
      · exact Or.inl (Nat.lt_of_lt_of_le (by omega : off+i.val<off+2) (left.trans lo))
      · exact Or.inr ((hi.trans right).trans (Nat.le_add_right _ _)))
    cases Except.ok.inj (again.symm.trans mid)
    exact ⟨val,old,mid,final⟩

end ElfDenotation.EagerPlaced
