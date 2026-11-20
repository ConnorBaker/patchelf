import StoredSonamePlan
import SonameProjection

open Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Research.StoredSoname

def Slot.result {v src text role} (s : Slot v src text role) :=
  role.rows.setIfInBounds s.index (14,s.dest)

def Numeric {v src text} (p : Plan v src text) : Prop :=
  v.format.rows (emit src p.words) p.linked.table = .ok p.linking.result ∧
    v.format.rows (emit src p.words) p.runtime.table = .ok p.running.result

def qualifyNumeric {v src text} (p : Plan v src text) : Except String (PLift (Numeric p)) := do
  let ⟨l,hl⟩ ← Soname.qualifyRows v.format src p.words p.linked.table p.linked.rows.size
  let ⟨r,hr⟩ ← Soname.qualifyRows v.format src p.words p.runtime.table p.runtime.rows.size
  let ⟨le⟩ ← Soname.demand (l = p.linking.result) "linked non-SONAME row changed"
  let ⟨re⟩ ← Soname.demand (r = p.running.result) "runtime non-SONAME row changed"
  return ⟨le ▸ hl,re ▸ hr⟩

end Patchelf.Research.StoredSoname
