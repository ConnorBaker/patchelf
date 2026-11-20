import Patchelf.Elf.ClassPlacement

namespace Patchelf.Research.StoredNeeded
open Patchelf.Elf ClassView

/-- One physical word can be interpreted in independently selected string tables. -/
structure Site where
  version : Bool
  word : Span
  index : Nat
  runtime : StringTable
  linked : StringTable

abbrev Names := ByteArray × ByteArray

def Site.names (s : Site) (i : Nat) : Option Names := do
  return (← s.runtime.lookup i, ← s.linked.lookup i)

def Site.codes (s : Site) := List.range (min (min s.runtime.bytes.size s.linked.bytes.size) (256^s.word.len))

/-- The stored-code policy considers every suffix start in both original tables. -/
def Site.choose (s : Site) (wanted : Names) :=
  s.codes.find? (fun i => decide (s.names i = some wanted))

theorem Site.choose_iff (s : Site) (wanted : Names) :
    (s.choose wanted).isSome ↔ ∃ i ∈ s.codes, s.names i = some wanted := by
  simp [choose,List.find?_isSome]

theorem Site.choose_sound {s : Site} {wanted : Names} {i : Nat} (h : s.choose wanted = some i) :
    s.names i = some wanted := of_decide_eq_true (List.find?_some (p := fun n => decide (s.names n = some wanted)) h)

def read (file : ByteArray) : Except String (Format × List Site) := do
  let v ← view file
  let f := v.format
  let di ← uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC"
  let ph := f.field file f.program (v.phBase di)
  let dyn ← v.backing file (ph .address) (ph .fileSize)
  need (dyn.pos == ph .offset) "PT_DYNAMIC has inconsistent backing"
  let si ← uniqueIndex v.sections (fun s => s.kind == 6 && s.addr == ph .address && s.file == dyn) "SHT_DYNAMIC"
  let linked := fun (i : Nat) => do
    let some sec := v.sections[i]? | throw "missing owner"
    let some pool := v.sections[sec.link]? | throw "missing linked pool"
    need (pool.kind == 3 && pool.file.within file.size) "invalid linked string table"
    return (⟨pool.file.bytes file⟩ : StringTable)
  let ds ← linked si
  let rows ← f.rows file dyn
  let coordinate := fun (tag : Nat) => do
    let n ← uniqueIndex rows (fun r => r.1 == tag) "DYNAMIC coordinate"
    let some (_,value) := rows[n]? | throw "coordinate missing"
    return value
  let rt : StringTable := ⟨(← v.backing file (← coordinate 5) (← coordinate 10)).bytes file⟩
  let mut sites := #[]
  for ((tag,i),n) in rows.zipIdx do
    if tag == 1 then
      sites := sites.push ⟨false,f.dynamic.locate .value (dyn.pos+n*f.dynamic.size),i,rt,ds⟩
  if rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) then
    let va ← coordinate 0x6ffffffe
    let count ← coordinate 0x6fffffff
    let vi ← uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == va) "runtime-associated VERNEED"
    let some ver := v.sections[vi]? | throw "missing version table"
    need (ver.file == (← v.backing file va ver.file.len) && 0 < count && count ≤ ver.file.len/16 &&
      count == f.field file f.sectionTable (v.shBase vi) .info)
      "inconsistent version need extent"
    let vs ← linked vi
    let mut pos := ver.file.pos
    for n in [:count] do
      need (pos+16 ≤ ver.file.pos+ver.file.len) "truncated version header"
      sites := sites.push ⟨true,⟨pos+4,4⟩,f.read file (pos+4) 4,rt,vs⟩
      let next := f.read file (pos+12) 4
      need (if n+1 == count then next == 0 else next ≥ 16 && next%4 == 0) "version count or link differs"
      pos := pos+next
  return (f,sites.toList)

def meaning (s : Site) : Except String (Bool × Names) := do
  let some names := s.names s.index | throw "invalid source string reference"
  return (s.version,names)

def observe (file : ByteArray) := do
  let (_,sites) ← read file
  sites.mapM meaning

/-- Last option wins, each name is substituted once as read from the source. -/
def action (options : List Names) (old : Bool × Names) : Bool × Names :=
  let renamed := fun name => (options.reverse.lookup name).getD name
  (old.1,renamed old.2.1,renamed old.2.2)

private def marked (r : Except String α) : Except String {a // r = .ok a} :=
  match r with | .ok a => .ok ⟨a,rfl⟩ | .error msg => .error msg

def set (file : ByteArray) (options : List Names) :
    Except String { out : ByteArray // ∃ old, observe file = .ok old ∧ observe out = .ok (old.map (action options)) } := do
  let ⟨(f,sites),source⟩ ← marked (read file)
  let ⟨old,observed⟩ ← marked (sites.mapM meaning)
  let mut out := file
  for s in sites do
    let orig ← meaning s
    let goal := action options orig
    if orig != goal then
      let some i := s.choose goal.2 | throw "no common stored index for runtime and section names"
      out ← f.put out [(.value,s.word.len)] s.word.pos .value i
  let ⟨fresh,h⟩ ← marked (observe out)
  if eq : fresh = old.map (action options) then
    return ⟨out,old,by simp [observe,source,observed,Bind.bind,Except.bind],eq ▸ h⟩
  else throw "emitted owner observations differ"
end Patchelf.Research.StoredNeeded
