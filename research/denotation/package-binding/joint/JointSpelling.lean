import FixedSpelling
import Batteries.Tactic.OpenPrivate

namespace JointSpelling
open Editor Header Dynamic FixedSpelling
open private Image image Image.strtab Image.pool Image.metadata Image.dynamic Image.ss
  Image.references Image.operandQuery Image.placementReads geometryQuery retire Reference.name
  Reference.toOperand Operand.offset Operand.width Operand.index Operand.role from Editor.Dynamic

private def cells (w : Nat × ByteArray) : Cells :=
  w.2.data.toList.mapIdx fun i b => (w.1+i,b)

/-- Choose one contribution from each original field. Check aliases before descending. -/
def select (src : ByteArray) : List (List Cells) → Cells → Option Cells
  | [], used => some used
  | offers :: rest, used => offers.findSome? fun extra =>
    let all := extra ++ used
    if Compatible src all then select src rest all else none

/-- Successful search meets one entire contribution from every field and all initial retirements. -/
theorem select_spec {src groups seed out} (initial : Compatible src seed)
    (found : select src groups seed = some out) :
    Compatible src out ∧ seed ⊆ out ∧ ∀ offers ∈ groups, ∃ offer ∈ offers, offer ⊆ out := by
  induction groups generalizing seed with
  | nil =>
    simp only [select, Option.some.injEq] at found
    subst out
    simp [initial]
  | cons offers rest ih =>
    obtain ⟨extra,belongs,step⟩ := List.exists_of_findSome?_eq_some found
    dsimp only at step
    split at step <;> rename_i fit
    · obtain ⟨valid,all,tail⟩ := ih fit step
      refine ⟨valid, List.Subset.trans (by simp) all, ?_⟩
      intro group h
      rcases List.mem_cons.mp h with rfl | later
      · exact ⟨extra,belongs,List.Subset.trans (by simp) all⟩
      · exact tail group later
    · contradiction

/-- Each physical index and its spelling may change together. No extra pool space is assumed. -/
def realize (src : ByteArray) (req : Request) (mandatoryRetirement := false) : Except String ByteArray := do
  let v ← image src
  let refs ← Image.references v src
  let f := format src
  let pool := Image.pool v
  let base := (Image.strtab v).file.pos
  let dyn := (Image.dynamic v).file
  unless !cacheMarker src && refs.any (fun r => Operand.role (Reference.toOperand r) == .dynamic 29) do
    throw "requires existing RUNPATH and no persistent loader cache"
  let (_,foreign) ← Image.placementReads v src
  let tables ← readDirectory src
  let geometry := (geometryQuery tables).run.spans src
  let operands := (Image.operandQuery v src.size).run.spans src
  let mut versionShape := []
  for sec in Image.ss v do
    if sec.kind == 0x6ffffffe then
      let count ← f.read src (sec.base + f.pick 28 44) 4
      versionShape := (Versions.sites f src.size sec.file.pos sec.file.len count false).run.spans src ++ versionShape
  let stable := Image.metadata v ++ foreign ++ versionShape
  let poolReads := stable ++ geometry ++ operands
  let retired := (retire v src foreign refs req).map fun (i,raw) => (base+i,raw)
  unless preserves src poolReads retired do throw "retirement changes original structural or foreign bytes"
  let seed := retired.flatMap cells
  unless Compatible src seed do throw "incompatible path retirement"
  let choices ← refs.mapM fun r => do
    let op := Reference.toOperand r
    let role := Operand.role op
    let index := Operand.index op
    let word : Area := ⟨Operand.offset op, Operand.width op⟩
    let original := Reference.name r
    let (wanted,name) := req (role,original)
    unless wanted == role && !name.data.contains 0 do throw "changed role or embedded NUL"
    unless name == original || [Role.dynamic 1,.dynamic 29,.versionFile].contains role do
      throw "requested change outside NEEDED, RUNPATH and version-provider spellings"
    let enc := fun i => (word.pos, f.encode i word.len)
    let spelling := fun i => (base+i, name.push 0)
    if name == original then return [cells (enc index) ++ cells (spelling index)]
    let prior := if name.size ≤ original.size then [index] else []
    let resident := (List.range pool.size).filter fun i =>
      pool[i]? == some (name[0]?.getD 0) && (StringPool.lookup pool i).toOption == some name
    let controls := stable ++ geometry.filter (fun a => !((role == .dynamic 1 || role == .dynamic 29) && a == dyn)) ++
      operands.filter (fun a => !(role == .versionFile && a == word))
    return (prior ++ resident).filterMap fun i => do
      guard (i < 256^word.len && i+name.size < pool.size)
      guard (preserves src controls [enc i] && preserves src poolReads [spelling i])
      return cells (enc i) ++ cells (spelling i)
  let (forced,branches) := choices.partitionMap fun offers =>
    match offers with | [only] => .inl only | more => .inr more
  let fixed := forced.flatten ++ (if mandatoryRetirement then seed else [])
  unless Compatible src fixed do throw "incompatible forced fields or retirement"
  let some assigned := select src branches fixed | throw "no compatible incumbent or resident spelling"
  return install (install src seed) assigned
/-- Compose the existing dependency and search-path meanings for the two-command comparison. -/
def derive (src old newName path : ByteArray) (mandatoryRetirement := false) : Except String ByteArray :=
  realize src (setSearchPath false path ∘ replaceNeeded [(old,newName)]) mandatoryRetirement
end JointSpelling
