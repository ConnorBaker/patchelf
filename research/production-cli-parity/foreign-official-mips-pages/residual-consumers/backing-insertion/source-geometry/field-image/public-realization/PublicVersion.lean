import Realize
import MipsVersionPublication
open Patchelf Elf ClassView Fields Fields.Columns Fields.VersionGrowth
namespace Patchelf.Research.Growth
def commonVersions (x : Ready src raw page) : Except String (Common x.choice.plan (mipsPathVersions src) mipsPathVersions) :=
  sysvNoRelVersionPlan src x.o.v x.o.v x.choice.plan (x.o.move x.b raw) _ x.original x.choice.profile
    x.roles.geometry x.choice.format.symm x.roles.names x.roles.dynamic x.roles.strings x.roles.moved
    x.roles.rows x.roles.active x.roles.mapped

def qualifyOthers (x : Ready src raw page)
    (mapped : ∀ out, x.choice.plan.emit=.ok out → retainMipsRoles src out (some (action raw))=.ok ()) :
    Except String (Qualified src raw page) := do
  let ob ← Objects.original src x.o.v x.choice.plan (x.o.move x.b raw) _ x.choice.profile x.roles.geometry
  let ver ← commonVersions x
  let ⟨rel⟩ ← originalRel src x.b raw x.o x.refs page x.choice x.original x.scrub x.roles
  return ⟨x,mapped,fun b em => ⟨Objects.check ob.property.1 (ob.property.2 b em),(ob.property.2 b em).trans ob.property.1.symm⟩,
    fun b em => ⟨admit src raw 15 x.choice.plan ver em,(ver.property.2 b em).trans ver.property.1.symm⟩,rel⟩
end Patchelf.Research.Growth
