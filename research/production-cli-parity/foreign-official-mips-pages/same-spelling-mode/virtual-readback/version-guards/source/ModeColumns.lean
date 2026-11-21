import ModeCapture
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual
theorem HeaderSource.sectionFields (r : HeaderSource src ws) (selected : view src=.ok v)
    (i : Nat) (hi : i<v.sections.size) :
    v.format.field (emit src ws) v.format.sectionTable (v.shBase i)=
      v.format.field src v.format.sectionTable (v.shBase i) := by
  have same : v=r.model := Except.ok.inj (selected.symm.trans r.source)
  subst v
  have bound : i<r.h .shnum := by
    simpa [HeaderSource.model,Fields.Columns.metadata,Fields.Columns.tabulate] using hi
  change r.f.field (emit src ws) r.f.sectionTable (r.h .shoff+i*r.f.sectionTable.size)=
    r.f.field src r.f.sectionTable (r.h .shoff+i*r.f.sectionTable.size)
  rw [←r.fits.sh]
  exact table_fields r.f r.f.sectionTable _ _ _ r.sectionKeep r.fits.sht r.fits.sh i bound

end ModeVirtual
