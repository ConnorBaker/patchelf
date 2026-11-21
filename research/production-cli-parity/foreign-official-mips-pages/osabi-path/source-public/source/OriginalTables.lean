import TableMode
open Patchelf.Elf ClassView StoredNeeded

namespace ModeWitness
private def original (r : Except String α) : Except String {z // r = .ok z} :=
  match r with
  | .ok z => .ok ⟨z,rfl⟩
  | .error why => .error why

def tables (v : View) (src : ByteArray) := do
  let dyn ← v.section src ".dynamic"
  let some pool := v.sections[dyn.link]? | throw "no linked source pool"
  let (roles,_) ← v.mipsTables src dyn pool fun layers rows extent => do
    let got ← v.mipsGotSpan src layers rows (← versionDefinitionTagValue rows 0x70000011)
    return (extent,[got])
  return roles

structure Scene (src text : ByteArray) (tag : Nat) where
  v : View
  seen : view src = .ok v
  roles : List DynamicStringRole
  origins : tables v src = .ok roles
  ws : Words
  rows : ∀ i : Fin roles.length, let r := roles[i]
    v.format.rows (emit src ws) r.table = .ok (r.rows.map (ModeSource.tagOnly tag))
  decoded : ∀ i : Fin roles.length, let r := roles[i]
    ∃ old, refStrings (r.pool.bytes src) r.rows = .ok old ∧
      (v.format.rows (emit src ws) r.table >>= refStrings (r.pool.bytes (emit src ws))) =
        .ok (ModeSource.retagText tag text old)

structure Source (src text : ByteArray) (tag : Nat) extends Scene src text tag where
  reads : List Span
  plan : mipsModePlan v src text tag = .ok (ws,reads)
  emitted : DynamicRows.write src ws reads = .ok (emit src ws)

instance : Coe (Source src text tag) (Scene src text tag) := ⟨Source.toScene⟩

def scene (src text : ByteArray) (tag : Nat) (ws : Words) : Except String {q : Scene src text tag // q.ws=ws} := do
  let ⟨v,seen⟩ ← original (view src)
  let ⟨roles,origins⟩ ← original (tables v src)
  if lic : Licensed src ws [] then
    let hit := fun (i : Fin roles.length) => ModeSource.textGoal src ws [] lic v.format roles[i] tag text
    if good : ∀ i, (hit i).isSome then
      return ⟨⟨v,seen,roles,origins,ws,fun i => ((hit i).get (good i)).down.1,
        fun i => ((hit i).get (good i)).down.2⟩,rfl⟩
    throw "original scalar or path interpretation differs"
  throw "conflicting original write"

def acquire (src text : ByteArray) (tag : Nat) : Except String (Source src text tag) := do
  let ⟨v,seen⟩ ← original (view src)
  let ⟨roles,origins⟩ ← original (tables v src)
  let ⟨(ws,reads),plan⟩ ← original (mipsModePlan v src text tag)
  if lic : Licensed src ws reads then
    let hit := fun (i : Fin roles.length) => ModeSource.textGoal src ws reads lic v.format roles[i] tag text
    if good : ∀ i, (hit i).isSome then
      return ⟨⟨v,seen,roles,origins,ws,
        fun i => ((hit i).get (good i)).down.1, fun i => ((hit i).get (good i)).down.2⟩,reads,plan,DynamicRows.write_useful lic⟩
    throw "original scalar or path interpretation differs"
  throw "conflicting original write"
end ModeWitness

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    for tag in [15,29] do
      let result := (ModeWitness.acquire src "/nonexistent".toUTF8 tag).map fun s => s.roles.map (·.table.pos)
      IO.println s!"{System.FilePath.fileName path} mode={tag} {repr result}"
