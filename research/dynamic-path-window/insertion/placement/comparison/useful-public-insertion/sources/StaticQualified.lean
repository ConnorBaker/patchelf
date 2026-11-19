import StaticSiteReaders
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open NameOnly.RuntimeCore SharedDefinitionProbe
open private staticSymbols sectionSite in PathWindowEdit.qualifiedSites

theorem qualified (after : DirectBoundary.Boundary dst) (values : Nat → Option UInt64) (cells : List Cell)
    (statics : staticSymbols dst after = .ok (base,edited after.image.order values cells))
    (rootAddress : field after.image.layout.sectionRow .address = after.image.layout.program.address.val)
    (one : cells.zipIdx.filter (fun e => label e.1) = [(dyn,i)])
    (localSym : (dyn.rest ⟨0,by decide⟩).toNat / 16 = 0)
    (ownerOk : owner after.image.order dyn = 65521 ∨ owner after.image.order dyn = after.image.layout.binding.index)
    (wanted : values i = some v) (root : v.toNat = after.image.layout.program.address.val)
    (gotRow : (after.image.sections.rows.zip after.image.sections.names).filter
      (fun pair => pair.2.val == ".got".toUTF8.data.toList) = [got])
    (kind : field got.1 .kind = 1) (room : 8 ≤ field got.1 .fileSize)
    (gotRead : ((GrowRead.readSpan (⟨field got.1 .offset⟩ : Span 8)).run dst).value = .ok raw)
    (gotValue : (scalar64 after.image.order raw).toNat = v.toNat)
    (sectionOne : cells.zipIdx.filter (fun e => isSection after.image.order after.image.layout.binding.index e.1) = [(sec,k)])
    (sectionValue : values k = some v) :
    PathWindowEdit.qualifiedSites dst after = .ok (base+i*24+8,field got.1 .offset,base+k*24+8) := by
  have sel := select_edited after.image.order values cells label (fun _ _ => rfl) one
  unfold label at sel
  have ss := section_site (base := base) after.image.order values cells sectionOne sectionValue
  rw [root] at ss
  have owned : (owner after.image.order (edit after.image.order (some v) dyn) == 65521 ||
      owner after.image.order (edit after.image.order (some v) dyn) == after.image.layout.binding.index) = true := by
    simpa only [edit_owner,Bool.or_eq_true,beq_iff_eq] using ownerOk
  unfold owner at owned
  have val := edit_value after.image.order v dyn
  unfold value at val
  unfold PathWindowEdit.qualifiedSites
  simp only [rootAddress,beq_self_eq_true,require,↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind,
    statics,sel,wanted,edit_info,localSym,owned,val,root,gotRow,kind,decide_eq_true room,Bool.and_self,gotRead,gotValue,ss]
end ElfDenotation.TypedGapInsertion.StaticSites
