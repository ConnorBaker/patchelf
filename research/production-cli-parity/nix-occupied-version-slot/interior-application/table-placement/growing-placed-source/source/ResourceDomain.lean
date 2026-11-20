import Command
open Patchelf.Elf ClassView MappedPathSet
open OriginalComparison.ForceCLI
open FixedOrigin.GrowingNames.Transport
namespace FixedOrigin.Normal.Structural
set_option linter.unusedSimpArgs false

/-- Availability expressed on original and plan-resource readers.
A proof supplies a value by case analysis on the same actual computation. -/
structure Available (a : Except String α) : Prop where
  ok : a.isOk = true

def Available.value {a : Except String α} (h : Available a) : α :=
  match r : a with
  | .ok x => x
  | .error _ => False.elim (by have := h.ok; simp [r,Except.isOk,Except.toBool] at this)

theorem Available.read {a : Except String α} (h : Available a) : a = .ok h.value := by
  cases a with
  | error e => exact False.elim (by have := h.ok; contradiction)
  | ok x => rfl

/-- These are the three independent resource questions asked at a role stage. -/
structure RoleResources (src text : ByteArray) {h : GrowRows.Source src e text} (g : NamesOf h)
    (before : Array (Nat × Nat)) (base len : Nat) (s : PathNameSource) (old : pathNameSource src = .ok (some s))
    (r : PathNameSource) (fresh : pathNameSource dst = .ok (some r))
    (orig : GrowingNames.SymbolTrace.Observation src s) (target : GrowingNames.SymbolTrace.Observation dst r) (origins : GrowingNames.SymbolTrace.Origins target)
    (q : Version.Output dst) (pool : Version.PoolOrigin dst (Version.editedPool h))
    (readPools : Pools r (Version.editedPool h).bytes) (rows : RoleSchedule r (before.map (edit base len h.v.dynstr.size))) : Prop where
  symbolNames : Available (GrowingNames.SymbolTrace.Licensed.compare g.kept pool orig target origins readPools)
  originalStrings : Available (sourceEffects g before base len s r (references old) (references fresh)
    symbolNames.value.down readPools rows)
  versionRecords : Available (Version.traceVersions src q orig target symbolNames.value.down pool g.kept
    (fun i hi j hj => .ok ⟨poolEvidence fresh i hi j hj⟩))

theorem RoleResources.success
    (a : RoleResources (dst:=dst) src text g before base len s old r fresh orig target origins q pool readPools rows)
    (objects : Objects.Retained src dst s r) (reloc : retainRuntimeRelocations src dst = .ok ()) :
    Available (observed src text g before base len s old r fresh orig target origins q pool readPools rows objects reloc) := by
  constructor
  unfold observed
  rw [a.symbolNames.read]
  cases hv : a.symbolNames.value with | up syms =>
    simp only [pure,Except.pure,bind,Except.bind]
    have path := a.originalStrings.read
    have versions := a.versionRecords.read
    simp only [hv] at path versions
    rw [path]
    cases a.originalStrings.value with | up vals =>
      obtain ⟨request,policy⟩ := vals
      rw [versions]
      rfl
end FixedOrigin.Normal.Structural
#print axioms FixedOrigin.Normal.Structural.RoleResources.success
