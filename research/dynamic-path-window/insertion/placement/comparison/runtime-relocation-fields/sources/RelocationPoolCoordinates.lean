import RelocationNames
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings NameOnly.RuntimeCore

theorem required_selected (hit : RoleCore.required rows tag = .ok value) :
    NameOnly.RuntimeCore.selector rows tag = .ok (some value) := by
  unfold RoleCore.required at hit
  cases h : NameOnly.RuntimeCore.selector rows tag with
  | error err => simp [h,Bind.bind,Except.bind] at hit
  | ok o => cases o <;> simp_all [Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem symbols_pool (input : Input) (pool : SharedDynamicFormat.PoolData)
    (sy : symbols src input = .ok sym)
    (poolRead : SharedDynamicFormat.decodePool [SharedDynamicFormat.poolOwner,SharedDynamicFormat.versionOwner]
      src input.programs input.rows = .ok pool) :
    sym.offset=pool.offset ∧ sym.size=pool.size := by
  obtain ⟨pa,pz,e,mapped,origin⟩ := SharedDynamicFormat.decodePool_selected poolRead
  have pa := required_selected pa
  have pz := required_selected pz
  unfold symbols at sy
  cases hc : coordinates input with
  | error err => simp [hc,Bind.bind,Except.bind] at sy
  | ok coords =>
    obtain ⟨address,pointer,size⟩ := coords
    have vals : pointer=pool.address ∧ size=pool.size := by
      unfold coordinates at hc
      change NameOnly.RuntimeCore.selector input.rows 5 = .ok (some pool.address) at pa
      change NameOnly.RuntimeCore.selector input.rows 10 = .ok (some pool.size) at pz
      rw [pa,pz] at hc
      cases hs : NameOnly.RuntimeCore.selector input.rows 11 with
      | error err => simp [hs,Bind.bind,Except.bind] at hc
      | ok entry =>
        simp only [hs,Bind.bind,Except.bind] at hc
        cases hg : (require (entry == some 24) "requires DT_SYMENT=24" : Except String Unit) with
        | error err => simp [hg] at hc
        | ok u =>
          simp only [hg] at hc
          cases ha : NameOnly.RuntimeCore.selector input.rows 6 with
          | error err => simp [ha] at hc
          | ok a => cases a <;> simp_all [Bind.bind,Except.bind,Pure.pure,Except.pure]

    obtain ⟨rfl,rfl⟩ := vals
    simp only [hc,mapped,Bind.bind,Except.bind,Pure.pure,Except.pure] at sy
    cases sy
    exact ⟨origin,rfl⟩
end ElfDenotation.RelocationNames
