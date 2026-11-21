import SelectedCoordinates
import OrderedImports
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport
namespace SelectedCoordinates
theorem agree {src ws s t r u} (h : OrderedImports.Cells src ws s t r {u with rows:=r.rows})
    (fmt : t.view.format=s.view.format)
    (coords : ∀ tag ∈ [6,0x6ffffff0], address u tag = address r tag)
    (absent : defRoots u=#[]) (d : List Demand) :
    OrderedImports.Agree (roleImports src s.view r d) (roleImports (emit src ws) t.view u d) := by
  obtain ⟨sym,ver,hs,hv,_⟩ := h.backed
  have sd := (coords 6 (by simp)).trans hs
  have vd := (coords 0x6ffffff0 (by simp)).trans hv
  have defs := (local_absent (emit src ws) t.view {u with rows:=r.rows} h.oldDefs).trans
    (local_absent (emit src ws) t.view u absent).symm
  have eqn := rows (emit src ws) t.view u d r.rows sym ver sd vd hs hv defs
  obtain ⟨v,a,b⟩ := h.agree fmt d
  exact ⟨v,a,eqn.symm.trans b⟩
end SelectedCoordinates
#print axioms SelectedCoordinates.agree
