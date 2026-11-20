import PackagingRunpath
namespace ElfDenotation.RoleOperands
open Growth LocalRoles RoleCore RelocationNames EagerVersym TypedRelocations
local instance : QueryPolicy := aarch64Names

/-- The separate optional role slots preserve presence, membership and row order.
The address field inside each RELA row remains the relocation target. -/
def rows (data : Option RoleData) := data.map (·.2.2)

def observe (src : Buffer) := do
  let (main,plt) ← geometry src
  let names ← RelocationNames.observe src
  let eager ← EagerVersym.observe src
  return ((rows main,rows plt),names,eager)

private theorem geometry_ok (ok : RelocationNames.observe src = .ok ns) :
    ∃ g, geometry src = .ok g := by
  cases h : RuntimeRoles.capture src with
  | error e => simp [RelocationNames.observe,h,Bind.bind,Except.bind] at ok
  | ok v => exact ⟨(roleGeometry v.main,roleGeometry v.plt),by simp [geometry,h,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem reads (r : PackagingRunpath.Result src text) :
    PackagingRunpath.SameThree observe src r.sequence.middle r.sequence.output := by
  obtain ⟨gm,n,an,bn⟩ := r.sequence.middleRoles
  obtain ⟨gf,n',an',cn⟩ := r.sequence.finalRoles
  cases Except.ok.inj (an.symm.trans an')
  obtain ⟨g,ag⟩ := geometry_ok an
  obtain ⟨v,av,bv,cv⟩ := r.indices
  exact ⟨((rows g.1,rows g.2),n,v),by simp [observe,ag,an,av,Bind.bind,Except.bind,Pure.pure,Except.pure],
    by simp [observe,gm,ag,bn,bv,Bind.bind,Except.bind,Pure.pure,Except.pure],
    by simp [observe,gf,ag,cn,cv,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem useful (source : PackagingRunpath.Useful src text) :
    ∃ r, PackagingRunpath.run src text = .ok r ∧
      PackagingRunpath.SameThree observe src r.sequence.middle r.sequence.output := by
  obtain ⟨r,hit⟩ := PackagingRunpath.useful source
  exact ⟨r,hit,reads r⟩
end ElfDenotation.RoleOperands
