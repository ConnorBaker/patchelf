import RelocationNames
import RoleGeometryTransport
namespace ElfDenotation.RoleGeometry
open LocalRoles RoleCore Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeSymbolBindings RelocationNames

abbrev InputOrders (src middle output : Buffer) : Prop :=
  ∃ s m o : Input, readInput src = .ok s ∧ readInput middle = .ok m ∧ readInput output = .ok o ∧
    m.order = s.order ∧ o.order = s.order

def mapped (role : Option (RuntimeRoles.Range src order ps kind)) :=
  role.map fun r => (r.extent.address,r.extent.size,RuntimeRoles.extentBytes r.extent)

def rawRoles (src : Buffer) := do
  let roles ← RuntimeRoles.capture src
  return (mapped roles.main,mapped roles.plt)

private def encoded (order : ByteOrder) (role : Option (Nat × Nat × List (Row .rela))) :=
  role.map fun (address,size,rows) => (address,size,Table.encode order .rela rows)

private theorem mapped_eq (role : Option (RuntimeRoles.Range src order ps kind)) :
    mapped role = encoded order (roleGeometry role) := by
  cases role with
  | none => rfl
  | some r => exact congrArg (fun b => some (r.extent.address,r.extent.size,b)) r.actual_bytes.symm

private theorem raw_eq (input : readInput src = .ok s) :
    rawRoles src = (geometry src).map (fun (main,plt) => (encoded s.order main,encoded s.order plt)) := by
  cases cap : RuntimeRoles.capture src with
  | error err => simp [rawRoles,geometry,cap,Bind.bind,Except.bind,Except.map]
  | ok v =>
    have h : v.order = s.order := congrArg Prod.fst (Except.ok.inj
      (v.headerObserved.symm.trans (head_of_input input)))
    simp [rawRoles,geometry,cap,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map,mapped_eq,h]

set_option linter.concreteInstances false in
theorem raw_three [QueryPolicy] (inputs : InputOrders src middle output)
    (mid : geometry middle = geometry src) (out : geometry output = geometry src)
    (observed : ∃ v, RelocationNames.observe src = .ok v) :
    ∃ v, rawRoles src = .ok v ∧ rawRoles middle = .ok v ∧ rawRoles output = .ok v := by
  obtain ⟨s,m,o,rs,rm,ro,hm,ho⟩ := inputs
  rw [raw_eq rs,raw_eq rm,raw_eq ro,mid,out,hm,ho]
  obtain ⟨v,read⟩ := observed
  cases cap : RuntimeRoles.capture src with
  | error _ => simp [RelocationNames.observe,cap,Bind.bind,Except.bind] at read
  | ok _ => simp [geometry,cap,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map]
/-- Each file elects its own addresses. The requested contents retain only each
role's optional declared width and the corresponding mapped bytes. -/
def contents (src : Buffer) := (rawRoles src).map (Prod.map (Option.map Prod.snd) (Option.map Prod.snd))

set_option linter.concreteInstances false in
theorem contents_three [QueryPolicy] (inputs : InputOrders src middle output)
    (mid : geometry middle = geometry src) (out : geometry output = geometry src)
    (observed : ∃ v, RelocationNames.observe src = .ok v) :
    ∃ v, contents src = .ok v ∧ contents middle = .ok v ∧ contents output = .ok v := by
  obtain ⟨v,s,m,o⟩ := raw_three inputs mid out observed
  simp [contents,s,m,o,Except.map]
end ElfDenotation.RoleGeometry
