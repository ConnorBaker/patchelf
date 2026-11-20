import Patchelf.Elf.ClassPathSlot
import Patchelf.Elf.Validate

namespace Patchelf.Research.OccupiedPath
open Elf ClassView

abbrev Refs := Array (Nat × ByteArray)

def fromRows (v : View) (src : ByteArray) (rows : Array (Nat × Nat)) : Except String Refs := do
  let select := fun (tag : Nat) => do
    let i ← uniqueIndex rows (fun (k,_) => k == tag) "runtime string-table coordinate"
    let some (_,n) := rows[i]? | throw "missing tag"
    pure n
  let pool ← v.backing src (← select 5) (← select 10)
  refStrings (pool.bytes src) rows

/-- Section and runtime observations start at this file's own ELF header. -/
def strings (src : ByteArray) : Except String (Refs × Refs) := do
  let v ← view src
  let named ← v.dynamicStrings src
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let p := v.format.field src v.format.program (v.phBase i)
  let rows ← v.activeRuntimeRows src (p .address) (p .fileSize)
  return (named,← fromRows v src rows)

/-- This representation candidate changes only the two length fields of the
    runtime DYNAMIC program header. The linked section supplies the proposed extent. -/
def prepare (minimum : Bool) (src : ByteArray) : Except String ByteArray := do
  let v ← view src
  let s ← v.section src ".dynamic"
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let p := v.format.field src v.format.program (v.phBase i)
  need (s.kind == 6 && p .offset == s.file.pos && p .address == s.addr)
    "runtime and linked DYNAMIC have distinct origins"
  let a ← v.activeRuntimeRows src (p .address) (p .fileSize)
  let b ← v.format.rows src s.file
  need (a == b) "occupied DYNAMIC rows differ"
  let size := if minimum then (a.size+2)*v.format.dynamic.size else s.file.len
  need (size ≤ s.file.len) "linked DYNAMIC has no spare cell"
  let origin ← if minimum then do
    let si ← uniqueIndex v.sections (· == s) "linked DYNAMIC"
    v.format.put src v.format.sectionTable (v.shBase si) .fileSize size
  else pure src
  let revised ← v.format.put origin v.format.program (v.phBase i) .fileSize size
  v.format.put revised v.format.program (v.phBase i) .memorySize size

abbrev normalize := prepare false

def programExtent (file : ByteArray) : Except String Nat := do
  let v ← view file
  let i ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  return v.format.field file v.format.program (v.phBase i) .fileSize

/-- A significance lane of the re-elected ELF64 little-endian p_filesz field. -/
def observeByte (file : ByteArray) (watch : Option (Fin 8)) : Except String (Option Nat) := do
  match watch with
  | none => return none
  | some lane => return some ((← programExtent file) / 256^lane.val % 256)

abbrev Sample := Format × Array (RelocationTable × Bool)
def observedAlignment (f : Format) (addr : Nat) (table : RelocationTable) :=
  (table, table.records.isEmpty || addr % f.word == 0)
abbrev sample (file : ByteArray) := observeRuntimeRelocations file observedAlignment

deriving instance DecidableEq for Format, RelocationTable

def choose (src : ByteArray) (watch : Option (Fin 8)) : Except String ByteArray := do
  let old ← observeByte src watch
  let original ← strings src
  let oldRoles ← sample src
  let compatible (min : Bool) := do
    let form ← prepare min src
    need ((← observeByte form watch) == old) "chosen DYNAMIC extent changes elected byte"
    need (decide (original = (← strings form))) "source string views changed under normalization"
    need (decide (oldRoles = (← sample form))) "source relocation sample changed under normalization"
    return form
  match compatible false with
  | .ok form => return form
  | .error _ => compatible true

def realizeAt (src raw : ByteArray) (watch : Option (Fin 8)) : Except String ByteArray := do
  let canonical ← choose src watch
  let original ← strings src
  let old ← sample src
  let out ← setClassPath canonical raw false none 4096 false
  need ((parse src).isOk && (validateBytes out).isOk) "unsupported source or invalid output"
  let demand := original.1.push (29,raw)
  need (decide (original.1 = original.2) && decide ((← strings out) = (demand,demand)))
    "requested RUNPATH does not extend both occupied views"
  need (decide ((← sample out) = old)) "output changes elected relocation records or alignment"
  need ((← observeByte src watch) == (← observeByte out watch)) "output changes elected p_filesz byte"
  return out

abbrev realize (src raw : ByteArray) := realizeAt src raw none

def writeAt (source destination : System.FilePath) (raw : ByteArray) (watch : Option (Fin 8)) : IO Unit := do
  let src ← IO.FS.readBinFile source
  let out ← IO.ofExcept (realizeAt src raw watch)
  IO.FS.writeBinFile destination out

abbrev write (source destination : System.FilePath) (raw : ByteArray) := writeAt source destination raw none

end Patchelf.Research.OccupiedPath
