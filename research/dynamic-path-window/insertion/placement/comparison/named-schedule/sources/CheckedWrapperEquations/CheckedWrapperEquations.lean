import TypedGapInsertion
namespace ElfDenotation.CheckedWrapperEquations
open Growth LocalRoles RoleCore DirectBoundary CheckedGapInsertion
namespace Scalar
/-- Reuse the actual parsed middle boundary; each operation uses the SAME certifier. -/
def oldStep (before : Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : Except String
    (Σ dst : Buffer, {after : Boundary dst // readBoundary dst = .ok after ∧
      Effect before after request watch}) := do
  let dst ← match request with
    | some (mode,path) => GapInsertion.constructReusing src before mode path
    | none => PathWindowEdit.removeFirst src before true
  let after ← MonadAttach.attach (readBoundary dst)
  let effect ← certify before after.val request watch
  return ⟨dst,after.val,after.property,effect.down⟩

/-- Public entry point elects its context only from its actual source. -/
def oldRealize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    Except String {dst : Buffer // ∃ (before : Boundary src) (after : Boundary dst)
      (watch : InsertionContext.Watch), readBoundary src = .ok before ∧
      InsertionContext.watch src before = .ok watch ∧ readBoundary dst = .ok after ∧
      Effect before after request watch} := do
  let before ← MonadAttach.attach (readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  let result ← oldStep before.val request watch.val
  return ⟨result.1,before.val,result.2.val,watch.val,before.property,watch.property,
    result.2.property.1,result.2.property.2⟩

/-- Same independently source-elected watch survives BOTH transformations. -/
def oldRoundTrip (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String {dst : Buffer // ∃ (before : Boundary src) (middle : Buffer)
      (mid : Boundary middle) (after : Boundary dst) (watch : InsertionContext.Watch),
      readBoundary src = .ok before ∧ InsertionContext.watch src before = .ok watch ∧
      readBoundary middle = .ok mid ∧ readBoundary dst = .ok after ∧
      Effect before mid (some (mode,path)) watch ∧ Effect mid after none watch ∧
      entries after.image = entries before.image} := do
  let before ← MonadAttach.attach (readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  if absent : ((entries before.val.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true then
    let first ← oldStep before.val (some (mode,path)) watch.val
    let second ← oldStep first.2.val none watch.val
    have restored : entries second.2.val.image = entries before.val.image := by
      rw [second.2.property.2.ordered,first.2.property.2.ordered]
      exact InsertionInverse.remove_insert mode path (entries before.val.image) absent
    return ⟨second.1,before.val,first.1,first.2.val,second.2.val,watch.val,
      before.property,watch.property,first.2.property.1,second.2.property.1,
      first.2.property.2,second.2.property.2,restored⟩
  else throw "roundtrip source must have no selected path"

theorem sameStep (before : Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : oldStep before request watch = CheckedGapInsertion.step before request watch := rfl

theorem sameRealize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    oldRealize src request = CheckedGapInsertion.realize src request := rfl

theorem sameRoundTrip (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    oldRoundTrip src mode path = CheckedGapInsertion.roundTrip src mode path := rfl

end Scalar

namespace Named
def oldStep (before : DirectBoundary.Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : Except String
    (Σ dst : Buffer, {after : DirectBoundary.Boundary dst // DirectBoundary.readBoundary dst = .ok after ∧
      CheckedGapInsertion.Effect before after request watch}) := do
  let dst ← match request with
    | some (mode,path) => TypedGapInsertion.constructWithReuse true src before mode path
    | none => PathWindowEdit.removeFirst src before true
  let after ← MonadAttach.attach (DirectBoundary.readBoundary dst)
  let effect ← CheckedGapInsertion.certify before after.val request watch
  return ⟨dst,after.val,after.property,effect.down⟩

def oldRealize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    Except String {dst : Buffer // ∃ (before : DirectBoundary.Boundary src) (after : DirectBoundary.Boundary dst)
      (watch : InsertionContext.Watch), DirectBoundary.readBoundary src = .ok before ∧
      InsertionContext.watch src before = .ok watch ∧ DirectBoundary.readBoundary dst = .ok after ∧
      CheckedGapInsertion.Effect before after request watch} := do
  let before ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  let result ← oldStep before.val request watch.val
  return ⟨result.1,before.val,result.2.val,watch.val,before.property,watch.property,
    result.2.property.1,result.2.property.2⟩

/-- Same independently source-elected watch survives BOTH transformations. -/
def oldRoundTrip (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String {dst : Buffer // ∃ (before : DirectBoundary.Boundary src) (middle : Buffer)
      (mid : DirectBoundary.Boundary middle) (after : DirectBoundary.Boundary dst) (watch : InsertionContext.Watch),
      DirectBoundary.readBoundary src = .ok before ∧ InsertionContext.watch src before = .ok watch ∧
      DirectBoundary.readBoundary middle = .ok mid ∧ DirectBoundary.readBoundary dst = .ok after ∧
      CheckedGapInsertion.Effect before mid (some (mode,path)) watch ∧ CheckedGapInsertion.Effect mid after none watch ∧
      CheckedGapInsertion.entries after.image = CheckedGapInsertion.entries before.image} := do
  let before ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  if absent : ((CheckedGapInsertion.entries before.val.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true then
    let first ← oldStep before.val (some (mode,path)) watch.val
    let second ← oldStep first.2.val none watch.val
    have restored : CheckedGapInsertion.entries second.2.val.image = CheckedGapInsertion.entries before.val.image := by
      rw [second.2.property.2.ordered,first.2.property.2.ordered]
      exact InsertionInverse.remove_insert mode path (CheckedGapInsertion.entries before.val.image) absent
    return ⟨second.1,before.val,first.1,first.2.val,second.2.val,watch.val,
      before.property,watch.property,first.2.property.1,second.2.property.1,
      first.2.property.2,second.2.property.2,restored⟩
  else throw "roundtrip source must have no selected path"

theorem sameStep (before : Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : oldStep before request watch = TypedGapInsertion.step before request watch := rfl

theorem sameRealize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    oldRealize src request = TypedGapInsertion.realize src request := rfl

theorem sameRoundTrip (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    oldRoundTrip src mode path = TypedGapInsertion.roundTrip src mode path := rfl

end Named
end ElfDenotation.CheckedWrapperEquations
