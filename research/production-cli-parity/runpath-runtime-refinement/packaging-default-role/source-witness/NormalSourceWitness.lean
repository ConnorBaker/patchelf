import PackagingAppendUseful
open ElfDenotation Growth LocalRoles RoleCore PackagingAppend SymbolRunpathChoice
local instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

/-- The four-argument predecessor admitted these two current source alternatives. -/
theorem prior_source {src : Buffer} {text : Text} :
    Nonempty (Ready src text) ∨ Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy) →
      PackagingAppend.Useful src text := fun h => h.elim Or.inl (fun a => Or.inr (Or.inr ⟨rfl,a⟩))

private def witness (branch : String) (src : Buffer) (text : Text) : Except String (PLift (PackagingAppend.Useful src text)) := do
  if branch == "adjacent" then
    let a ← PackageVersions.qualifyPackageSequenceFor .adjacent src text EagerPlaced.policy
    return ⟨Or.inr (Or.inr ⟨rfl,⟨a⟩⟩)⟩
  if branch == "jmprel" then
    let a ← PackageVersions.qualifyPackageSequenceFor .jmprel src text EagerPlaced.policy
    return ⟨Or.inr (Or.inl ⟨a⟩)⟩
  let p ← RelocationNames.prepare src
  let c ← SymbolRunpathChoice.capture src
  let data ← MonadAttach.attach (PackageVersions.captureAt src p.input)
  if branch == "stored" then
    let s ← PoolSlot.prepare src text
    let w := storedWrites c.runtime
    let ⟨safe⟩ ← PoolSlot.checkFact (clear c w = true) "stored source"
    let ⟨ok⟩ ← PoolSlot.checkFact (PackagingAppend.extra p data.val w = true) "stored consumer"
    return ⟨Or.inl ⟨⟨p,c,data.val,data.property,Or.inl ⟨⟨⟨s.before,s.slots.next,s.slots.got,s.code.index,
      s.source,s.slots.room,s.code.denotes⟩,safe⟩,ok⟩⟩⟩⟩
  if branch == "vacant" then
    let plan ← PlacedPoolChoice.choose src text (PlacedSymbolChoice.guard c (PackagingAppend.extra p data.val))
    return ⟨Or.inl ⟨⟨p,c,data.val,data.property,Or.inr ⟨plan⟩⟩⟩⟩
  throw "unknown source branch"

def main (args : List String) : IO Unit := do
  let [branch,file,requested] := args | throw (IO.userError "stored|vacant|jmprel|adjacent INPUT TEXT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let raw := requested.toUTF8.data.toList
  if clean : ∀ b ∈ raw, b ≠ 0 then
    let source ← IO.ofExcept (witness branch src ⟨raw,clean⟩)
    have _success := PackagingAppend.useful source.down
    IO.println s!"original-source witness ({branch})"
  else throw (IO.userError "embedded NUL")
