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

structure Reading (s : ModeWitness.Scene src text tag) where
  programs : ∀ i, i<s.v.segments.size → s.v.format.field (emit src s.ws) s.v.format.program (s.v.phBase i) =
    s.v.format.field src s.v.format.program (s.v.phBase i)
  columns : ∀ i, i<s.v.sections.size → s.v.format.field (emit src s.ws) s.v.format.sectionTable (s.v.shBase i) =
    s.v.format.field src s.v.format.sectionTable (s.v.shBase i)
  worlds : List World
  original : phtWorlds s.v (fun i => s.v.format.field src s.v.format.program (s.v.phBase i)) .both=.ok worlds
  freshView : view (emit src s.ws)=.ok s.v
  freshWorlds : phtWorlds s.v (fun i => s.v.format.field (emit src s.ws) s.v.format.program (s.v.phBase i)) .both=.ok worlds
  each : ∀ w : Fin worlds.length, ∀ o : Fin worlds[w].2.2.length,
    Role s worlds[w].2.1 worlds[w].2.2[o]


def Capture.reading {s : ModeWitness.Source src text tag} (cap : Capture s) : Reading s.toScene :=
  ⟨cap.headerSource.programs s.seen,cap.headerSource.sectionFields s.seen,cap.worlds,cap.original,cap.freshView,cap.freshWorlds,cap.each⟩
instance {s : ModeWitness.Source src text tag} : Coe (Capture s) (Reading s.toScene) := ⟨Capture.reading⟩
end ModeVirtual
