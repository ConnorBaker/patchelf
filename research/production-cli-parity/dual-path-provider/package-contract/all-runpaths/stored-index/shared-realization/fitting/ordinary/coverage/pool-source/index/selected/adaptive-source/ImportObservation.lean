import CleanInput
import VersionForecast
open Patchelf Elf ClassView PathVersionNeeds
namespace SourceImport
def definitions (size : Nat) (read : Nat → Nat → Except String ByteArray) (v : View) (r : PathNameRole) : Except String (List Nat) := do
  let tags := r.rows.filter (·.1 == 0x6ffffffc)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERDEF"
  let f := v.format
  let mut va := start
  let mut indices := []
  for _ in [:size/20+1] do
    need (va%4 == 0 && va+20 ≤ 256^f.word) "invalid mapped VERDEF address"
    let header ← read va 20
    need (f.read header 0 2 == 1) "invalid mapped VERDEF revision"
    if f.read header 2 2 &&& 1 == 0 then indices := (f.read header 4 2 &&& 0x7fff)::indices
    let next := f.read header 16 4
    if next == 0 then return indices
    need (next ≥ 20 && next%4 == 0) "invalid mapped VERDEF next link"
    va := va+next
  throw "unterminated mapped VERDEF chain"

def role (read : Nat → Nat → Except String ByteArray) (defs : Unit → Except String (List Nat)) (v : View) (r : PathNameRole) (requirements : List Demand)
    : Except String Imports := do
  if r.uses.isEmpty then return #[]
  let syms ← importCoordinate r 6
  let vers ← importCoordinate r 0x6ffffff0
  let f := v.format
  let names := r.symbols.foldl (fun acc ns => if acc.size < ns.size then ns else acc) #[]
  let slots := slotMap requirements
  collect r.uses (fun u => do
    let i := u.val.2.2
    imported f names slots i (← read (syms+i*f.symbol.size) f.symbol.size)
      (fun _ => read (versionAddress vers i) 2))
    defs

def observed (file : SourceReads.File) (s : PathNameSource) (demands : Meaning) : Except String (List (Nat × List Imports)) := do
  (s.worlds.zip demands.2).mapM fun ((page,roles),(_,reqs)) => do
    return (page,← (roles.zip reqs).mapM fun (r,req) =>
      let read := SourceReads.bytes file s.view r.layers
      role read (fun _ => definitions file.size read s.view r) s.view r req)

theorem definitions_actual (bs v r) :
    definitions bs.size (v.runtimeBytes (some r.layers) bs) v r = localIndices bs v r := rfl

theorem version_default (src v r addr name) : versionBytes src v r addr name {} = v.runtimeBytes (some r.layers) src addr 2 := by
  simp [versionBytes]

theorem role_actual (bs v r d) : role (v.runtimeBytes (some r.layers) bs)
    (fun _ => localIndices bs v r) v r d=roleImports bs v r d := by
  simp only [role,roleImports,version_default]

theorem bytes_actual (bs v ls) : SourceReads.bytes (SourceReads.actual bs) v ls = v.runtimeBytes (some ls) bs :=
  funext fun _ => funext fun _ => SourceReads.bytes_actual ..

theorem observed_actual (bs s d) : observed (SourceReads.actual bs) s d=importsAt bs s d := by
  simp only [observed,importsAt,bytes_actual,show (SourceReads.actual bs).size=bs.size from rfl,definitions_actual,role_actual]
end SourceImport
