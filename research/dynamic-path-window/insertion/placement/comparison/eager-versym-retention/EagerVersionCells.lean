import EagerVersym
import RelocationFrame
import SymbolChoiceSource

namespace ElfDenotation.EagerVersym
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles

/-- Source virtual mapping and the byte sources needed by this one halfword. -/
def cellClear (v : View src) (base : Nat) (r : Row .rela) (writes : List (Nat × Nat)) : Bool :=
  match RuntimeRoles.mapExtent src v.programs (base + 2 * r.rawSymbol.toNat) 2 with
  | .error _ => false
  | .ok e => writes.all fun w => decide (RuntimeTrailingRemoval.Apart e.offset 2 w.1 w.2)

private theorem natural_eq {width : Nat} (old : (⟨offset⟩ : Span width).Fits src)
    (new : (⟨offset⟩ : Span width).Fits dst)
    (same : ∀ i : Fin width, dst.byte (offset+i.val) = src.byte (offset+i.val)) :
    ((readNatural order width offset).run dst).value = ((readNatural order width offset).run src).value := by
  rw [readNatural_field _ _ _ _ old,readNatural_field _ _ _ _ new]
  have eq : ((⟨offset⟩ : Span width).field dst new).getBytes dst.bytes =
      ((⟨offset⟩ : Span width).field src old).getBytes src.bytes := by
    funext i
    have h := same i
    have hi := i.isLt
    change offset + width ≤ _ at old new
    simpa only [Span.field,Field.getBytes,Field.index,Buffer.byte,
      dite_eq_left (show offset+i.val<dst.size by omega),
      dite_eq_left (show offset+i.val<src.size by omega)] using h
  simp only [Field.read,eq]

private theorem fields {width : Nat} (h : RuntimeRoles.mapExtent src ps addr width = .ok e) :
    e.address = addr ∧ e.size = width := by
  unfold RuntimeRoles.mapExtent at h
  split at h
  · cases attached : MonadAttach.attach (ElfDenotation.mapped (segments ps) addr width) with
    | error err => simp [attached,Bind.bind,Except.bind] at h
    | ok m =>
      simp only [attached,Bind.bind,Except.bind] at h
      split at h
      · cases h; exact ⟨rfl,rfl⟩
      · contradiction
  · contradiction

theorem versionAt_frame (v : View src) (v' : View dst) (order : v'.order=v.order)
    (programs : v'.programs=v.programs) (read : cellClear v base r writes = true)
    (frame : SymbolRunpathChoice.Framed src dst writes) :
    versionAt v' base r = versionAt v base r := by
  unfold cellClear at read
  cases hm : RuntimeRoles.mapExtent src v.programs (base + 2 * r.rawSymbol.toNat) 2 with
  | error err => simp [hm] at read
  | ok e =>
    simp only [hm] at read
    obtain ⟨ha,hw⟩ := fields hm
    let dest : RuntimeRoles.Extent dst v.programs :=
      ⟨e.address,e.offset,e.size,e.noWrap,e.mapping,by rw [frame.1];exact e.fits⟩
    have mapped := RelocationNames.map_complete dest
    change RuntimeRoles.mapExtent dst v.programs e.address e.size = .ok dest at mapped
    rw [ha,hw] at mapped
    have fits : e.offset+2 ≤ src.size := hw ▸ e.fits
    have reads := natural_eq (order:=v.order) (dst:=dst) (offset:=e.offset) (width:=2)
      (src:=src) fits (by change e.offset+2 ≤ dst.size; rw [frame.1];exact fits) (by
        intro i
        apply frame.2
        intro w member
        have c := of_decide_eq_true (List.all_eq_true.mp read w member)
        change e.offset+2 ≤ w.1 ∨ w.1+w.2 ≤ e.offset at c
        have := i.isLt
        rcases c with l|r <;> omega)
    change readVersion dst v'.order v'.programs base r = readVersion src v.order v.programs base r
    rw [programs,order]
    simp only [readVersion,hm,mapped,Bind.bind,Except.bind]
    change (Except.bind ((readNatural v.order 2 e.offset).run dst).value _) = _
    rw [reads]
    rfl
theorem versionAt_success (v : View src) (h : cellClear v base r writes = true) :
    ∃ val, versionAt v base r = .ok val := by
  unfold cellClear at h
  cases hm : RuntimeRoles.mapExtent src v.programs (base + 2 * r.rawSymbol.toNat) 2 with
  | error err => simp [hm] at h
  | ok e =>
    have fit : (⟨e.offset⟩ : Span 2).Fits src := (fields hm).2 ▸ e.fits
    simp [versionAt,readVersion,hm,readNatural_field _ _ _ _ fit,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
end ElfDenotation.EagerVersym
