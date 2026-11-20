import RoleSource

namespace Patchelf.Elf.ClassView

/-- Evidence from the original program table and the relocation consumers it elected. -/
def RoleRead (v : View) (bs : ByteArray) (ls : List LoadPages) (o : Nat)
    (obs : Format → Nat → RelocationTable → Array InitialWord → α) (out : Array α) : Prop :=
  ((v.dynamicExtents bs o).all (·.len == 0) = true ∧ out = #[]) ∨
  ∃ ext rows, v.dynamicExtents bs o = #[ext] ∧ ext.len ≠ 0 ∧
    v.activeRuntimeRows bs ext.pos ext.len (some ls) = .ok rows ∧
    v.observeRelocationRows bs (some ls) rows obs = .ok out

private theorem role_result (r : RoleRead v bs ls o obs x) :
    (do
      let es := v.dynamicExtents bs o
      if es.all (·.len == 0) then return #[]
      let (_,rs) ← v.readDynamicExtent bs (some ls) es "ambiguous runtime DYNAMIC"
      v.observeRelocationRows bs (some ls) rs obs) = .ok x := by
  rcases r with ⟨empty,rfl⟩ | ⟨e,rs,ext,nz,active,record⟩
  · simp only [empty,ite_true]; rfl
  · have rd : v.readDynamicExtent bs (some ls) #[e] "ambiguous runtime DYNAMIC" = .ok (e.pos,rs) := by
      change (do return (e.pos, ← v.activeRuntimeRows bs e.pos e.len (some ls))) = _
      rw [active]; rfl
    simp [ext,nz,rd,Bind.bind,Except.bind,record,pure,Except.pure]

theorem relocation_roles (header : view bs = .ok v) (pages : v.i386Pages bs = some ls)
    (roles : v.i386ProgramRoles bs ls = .ok [ma,op])
    (main : RoleRead v bs ls ma obs x) (opened : RoleRead v bs ls op obs y) :
    relocationViews bs View.i386ProgramRoles obs = .ok (v.format,[x,y]) := by
  unfold relocationViews
  simp only [show view bs = pure v from header,pure_bind,pages,
    roles,List.mapM_cons,List.mapM_nil]
  have m := role_result main
  have o := role_result opened
  dsimp only at m o
  simp only [pure_bind] at m o
  rw [m,o]
  rfl

/-- A physical alias supplies one read proof for two consumer positions. -/
theorem relocation_alias (header : view bs = .ok v) (pages : v.i386Pages bs = some ls)
    (roles : v.i386ProgramRoles bs ls = .ok [o,o]) (r : RoleRead v bs ls o obs x) :
    relocationViews bs View.i386ProgramRoles obs = .ok (v.format,[x,x]) :=
  relocation_roles header pages roles r r

theorem relocation_alias_flat (header : view bs = .ok v) (pages : v.i386Pages bs = some ls)
    (roles : v.i386ProgramRoles bs ls = .ok [o,o]) (r : RoleRead v bs ls o obs x) :
    observeRelocationSites bs obs = .ok (v.format,x) := by
  have elected : v.i386ProgramOrigins bs ls = .ok [o] := by
    unfold View.i386ProgramOrigins
    rw [roles]
    change (.ok ([o,o].eraseDups) : Except String _) = _
    simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  unfold observeRelocationSites relocationViews
  simp only [show view bs = pure v from header,pure_bind,pages,elected,List.mapM_cons,List.mapM_nil]
  have r₀ := role_result r
  dsimp only at r₀
  simp only [pure_bind] at r₀
  rw [r₀]
  change (Except.ok (v.format,#[x].flatten) : Except String _) = _
  simp

end Patchelf.Elf.ClassView
