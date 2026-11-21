import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView I386Image StoredNeeded OrderedAdd
namespace DependencyGuard
abbrev Rows := Array (Nat × Nat)
def names (p : Model) (frame : p.Frame) (g : Geometry p) (rows : Rows)
    (read : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows) :
    Except String {rs // p.v.stringRoles p.out pathStringTag=.ok rs} := do
  let ⟨linked⟩ ← p.linked frame g rows read
  let ⟨mapped⟩ ← p.mappedPath frame g rows read
  let ⟨rs,names⟩ ← getRead (refStrings p.move.payload rows pathStringTag)
  let l := (linked pathStringTag).trans names
  let m := (mapped pathStringTag).trans names
  return ⟨[rs,rs,rs],by
    unfold View.dynamicStrings at l
    unfold View.mappedRefs at m
    simp [View.stringRoles,View.stringRolesWith,l,g.mapped,g.selected,List.mapM_cons,m,bind,Except.bind,pure,Except.pure]⟩

end DependencyGuard
