import RelocationFrame
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations

/-- Optional (virtual address, byte size, ordered RELA rows) per elected role.
Separate memberships and presence survive even when the extent is empty. -/
def geometry (src : Buffer) := do
  let v ← RuntimeRoles.capture src
  return (roleGeometry v.main,roleGeometry v.plt)

theorem discover_transport (hit : RuntimeRoles.discover src order programs rows = .ok (main,plt))
    (sels : ∀ tag ∈ [7,8,9,23,2,20], RuntimeRoles.selector next tag = RuntimeRoles.selector rows tag)
    (rm : ∀ r, main=some r → ∃ f, RuntimeRoles.readRange dst order nextPrograms .main
      r.extent.address r.extent.size = .ok f ∧ f.rows = r.rows)
    (rp : ∀ r, plt=some r → ∃ f, RuntimeRoles.readRange dst order nextPrograms .plt
      r.extent.address r.extent.size = .ok f ∧ f.rows = r.rows) :
    ∃ m p, RuntimeRoles.discover dst order nextPrograms next = .ok (m,p) ∧
      roleGeometry m = roleGeometry main ∧ roleGeometry p = roleGeometry plt := by
  rw [discover_factored] at hit ⊢
  cases hm : roleRead src order programs rows .main 7 8 9 24
      "DT_RELAENT outside ELF64 RELA profile" "incomplete main RELA role" with
  | error => simp [hm,Bind.bind,Except.bind] at hit
  | ok m =>
    cases hp : roleRead src order programs rows .plt 23 2 20 7
        "JMPREL outside RELA runtime profile" "incomplete PLT relocation role" with
    | error => simp [hm,hp,Bind.bind,Except.bind] at hit
    | ok p =>
      simp only [hm,hp,Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
      cases hit
      obtain ⟨a,ha,ea⟩ := roleRead_transport hm (sels _ (by decide)) (sels _ (by decide)) (sels _ (by decide)) rm
      obtain ⟨b,hb,eb⟩ := roleRead_transport hp (sels _ (by decide)) (sels _ (by decide)) (sels _ (by decide)) rp
      exact ⟨a,b,by simp [ha,hb,Bind.bind,Except.bind,Pure.pure,Except.pure],ea,eb⟩
end ElfDenotation.RelocationNames
