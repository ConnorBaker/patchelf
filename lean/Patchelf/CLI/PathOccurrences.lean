module
public import Patchelf.CLI.PathSharing
public import Patchelf.Elf.MappedPathSet
public import Patchelf.Elf.Validate
public import Patchelf.Elf.PathlessMemory
public import Patchelf.Elf.PathVersionPlacement
@[expose] public section
namespace Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView

def multiple (source : PathNameSource) : Bool :=
  let many := fun (r : PathNameRole) => (MappedPathSet.paths r.strings).size > 1
  source.linked.any many || source.worlds.any (fun (_,rs) => rs.any many)

/-- The secondary RPATH consults physical suffix sharing, even across the old
terminator. A runtime table uses that role's own page images for both tables. -/
def shared (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (stop : Nat) : Except String Bool := do
  let f := v.format
  let start := occurrenceStart r.pool stop
  let hit := fun i => start ≤ i && i ≤ stop
  need (r.extent.len ≤ src.size) "path sharing table exceeds backing limit"
  let dyn ← if linked then pure (r.extent.bytes src)
    else v.runtimeBytes (some r.layers) src r.extent.pos r.extent.len
  let mut refs := 0
  for i in [:dyn.size/f.dynamic.size] do
    let at_ := i*f.dynamic.size
    if [1,14,15,29].contains (f.field dyn f.dynamic at_ .tag) &&
        hit (f.field dyn f.dynamic at_ .value) then
      refs := refs+1
      if refs > 1 then return true
  let mut tables := #[]
  if linked then
    let #[owner] := v.sections.filter (fun s => s.kind == 6 && s.file == r.extent)
      | throw "ambiguous linked path table"
    for tab in v.sections do
      if tab.kind == 11 && tab.link == owner.link then tables := tables.push (tab.file.bytes src)
  else
    let count := r.symbols.foldl (fun n ns => max n ns.size) 0
    if count > 0 then
      let addr ← dynamicValue r.rows 6 "ambiguous runtime symbols" "missing runtime symbols"
      tables := #[← v.runtimeBytes (some r.layers) src addr (count*f.symbol.size)]
  for symbols in tables do
    for i in [:symbols.size/f.symbol.size] do
      if hit (f.field symbols f.symbol (i*f.symbol.size) .name) then
        refs := refs+1
        if refs > 1 then return true
  return false

def roleGoal (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (raw : ByteArray) (force : Bool) (written : ByteArray := InterpSection.visible raw) : Except String PathStrings := do
  let path := written
  let tag := if force then 15 else 29
  let refs := r.strings
  let run := refs.toList.zipIdx.reverse.findSome? fun ((k,_),i) => if k == 29 then some i else none
  let rp := refs.toList.zipIdx.reverse.findSome? fun ((k,_),i) => if k == 15 then some i else none
  let some i := run.orElse (fun _ => rp) | return if raw.isEmpty then refs else refs.push (tag,some path)
  let some (_,some old) := refs[i]? | throw "invalid selected path occurrence"
  let converted := refs.set! i (tag,some path)
  if old == raw then return converted
  if !force && run.isSome then
    if let some other := rp then
      let some (_,index) := (r.rows.filter (fun row => pathStringTag row.1))[i]?
        | throw "missing selected path index"
      if raw.size > old.size || (← shared src v r linked (index+old.size)) then
        return converted.set! other (15,some path)
  return converted

def goal (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool) :
    Except String PathNameMeaning := do
  if !multiple s then
    let meaning := if raw.data.contains 0 then MappedPathSet.someMeaning else MappedPathSet.setMeaning
    return meaning s.meaning (InterpSection.visible raw) force
  let linked ← s.linked.mapM fun r => roleGoal src s.view r true raw force
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page, ← roles.mapM (fun r => roleGoal src s.view r false raw force))
  return MappedPathSet.normalize {s.meaning with linked,worlds}

/-- Only the elected linked occurrences store the complete counted input.
C-string decoding cannot itself distinguish different bytes after a NUL. -/
def checkCounted (src : ByteArray) (s target : PathNameSource) (raw : ByteArray)
    (force : Bool) : Except String Unit := do
  if !raw.data.contains 0 then return
  if !multiple s then
    return ← need (MappedPathSet.retainsCounted target raw) "section path does not retain full counted operand"
  need (s.linked.size == target.linked.size) "counted path section count differs"
  for (before,after) in s.linked.zip target.linked do
    -- Full raw is distinguishable from every original first-NUL spelling.
    let edited := MappedPathSet.paths (← roleGoal src s.view before true raw force raw)
    let rows := after.rows.filter (fun r => pathTag r.1)
    need (rows.size == edited.size) "counted path occurrence count differs"
    for ((_,text),(_,index)) in edited.zip rows do
      if text == some raw then
        need (after.pool.extract index (index+raw.size+1) == raw.push 0) "counted path bytes differ"

def check (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let some target ← pathNameSource out | throw "missing emitted path roles"
  if !multiple s then
    let _ ← MappedPathSet.checkElected src s target (InterpSection.visible raw) force out (raw.data.contains 0)
    checkCounted src s target raw force
  else
    checkCounted src s target raw force
    need (MappedPathSet.normalize target.meaning == (← goal src s raw force)) "published search-path occurrences differ"
    need (MappedPathSet.policies target == MappedPathSet.policies s) "retained dynamic policy changed"
    MappedPathSet.retainChanged src out
    PathVersionNeeds.check src s out target
  return out

def repairVersion (src : ByteArray) (roles : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray :=
  PathVersionPlacement.repair src roles out fun repaired => do
    let result ← check src roles raw force repaired
    need ((validateBytes result).isOk) "invalid version placement"
    return result

/-- Keep the original checker authoritative for a repaired ordinary transaction. -/
def checkOrRepair (src : ByteArray) (roles : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray :=
  match check src roles raw force out with
  | .ok result => .ok result
  | .error first => match repairVersion src roles raw force out with
    | .ok result => .ok result
    | .error _ => .error first

def choose (src : ByteArray) (source : Option PathNameSource) (raw : ByteArray) (force : Bool)
    (ordinary : Except String ByteArray) : Except String ByteArray := do
  if let some s := source then
    if multiple s then return ← ordinary >>= checkOrRepair src s raw force
    if !raw.data.contains 0 then
      return ← MappedPathSet.chooseSet src source raw force ordinary (some (repairVersion src s raw force))
  MappedPathSet.chooseRawSet src source raw force ordinary (fun out => (validateBytes out).isOk)
/-- A successful loader-specific observation can justify only an identity.
Other inputs keep the stricter path/name acquisition and its errors. -/
inductive Evidence where
  | registered (roles : Option PathNameSource)
  | memoryIdentity
  | separateDebug

def evidence (src raw : ByteArray) (force : Bool) : Except String Evidence := do
  let same := fun _ : Unit => (memorySamePath src raw force).isOk
  match pathNameSource src with
  | .error message =>
    if message == "unterminated dynamic table" && same () then return .memoryIdentity
    if (separateDebugPath src).isOk then return .separateDebug
    throw message
  | .ok roles =>
    let unread := fun (role : PathNameRole) => role.strings.any fun (tag,text) => pathTag tag && text.isNone
    if roles.any (fun s => s.worlds.any fun (_,rs) => rs.any unread) && same () then return .memoryIdentity
    return .registered roles

def Evidence.choose (resource : Evidence) (src raw : ByteArray) (force : Bool)
    (ordinary : Except String ByteArray) : Except String ByteArray :=
  match resource with
  | .memoryIdentity | .separateDebug => .ok src
  | .registered roles => PathOccurrences.choose src roles raw force ordinary

/-- Retry the same writer at an originally observed page size when its default
placement drops a loader world. An explicit placement size is authoritative. -/
def Evidence.place (resource : Evidence) (src raw : ByteArray) (force : Bool)
    (explicit : Option Nat) (writer : Option Nat → Except String ByteArray) :
    Except String ByteArray := do
  let ordinary := writer explicit
  match resource.choose src raw force ordinary with
  | .ok bytes => return bytes
  | .error first =>
    let .registered (some roles) := resource | throw first
    let .ok previous := ordinary | throw first
    if raw.data.contains 0 then
      if let .ok fixed := repairVersion src roles raw force previous then return fixed
    if explicit.isSome then throw first
    let .ok (some placed) := pathNameSource previous | throw first
    if placed.worlds.map Prod.fst == roles.worlds.map Prod.fst then throw first
    for page in (roles.worlds.map Prod.fst).mergeSort do
      if page > 4096 then
        if let .ok bytes := writer (some page) >>= check src roles raw force then return bytes
    throw first

end Patchelf.CLI.PathOccurrences
