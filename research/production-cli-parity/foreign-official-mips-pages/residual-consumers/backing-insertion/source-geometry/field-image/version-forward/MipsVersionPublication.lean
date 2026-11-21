import MipsFullVersions
open Patchelf Elf ClassView Fields
namespace Fields.VersionGrowth

def afterVersions (src out : ByteArray) := (do
  retainRuntimeRelocations src out
  pure out : Except String ByteArray)

/-- The remaining production checks, in their original order, for a fixed
    successfully placed buffer. -/
def checkedGrowth (src text : ByteArray) (tag : Nat) (out : ByteArray) := (do
  let _ ← mipsPathSource (← view src) src false
  let visible := (StringTable.findNullFrom text 0 0).getD text
  retainMipsRoles src out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
  need ((← mipsPathObjects src) == (← mipsPathObjects out)) "MIPS initial object value changed"
  afterVersions src out : Except String ByteArray)

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for Span, MappedVersym.Lookup, VersionReference.Request, VersionReference.Binding

/-- A common original/placement reading discharges the version guard at the real
growth continuation. The original and emitted readers run in the production order. -/
theorem admit (src text : ByteArray) (tag : Nat) (p : PlacementImage)
    (versions : Common p (mipsPathVersions src) mipsPathVersions) (em : p.emit=.ok out) :
    mipsGrowthWith src text tag (fun _ => .ok out) = checkedGrowth src text tag out := by
  simp only [mipsGrowthWith,checkedGrowth,afterVersions,versions.property.1,versions.property.2 out em,
    beq_self_eq_true,need,bind,Except.bind,pure,Except.pure]
  rfl
end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.admit
