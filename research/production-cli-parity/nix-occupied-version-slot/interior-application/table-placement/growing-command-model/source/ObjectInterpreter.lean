import GrowthLinked
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace FixedOrigin.Objects

/-- The actual nominal object interpreter, with scalar byte acquisition supplied
by the caller. Geometry and malformed-row branches are unchanged. -/
def rows (wholeNoteRole : Bool) (v : View) (read : Schema → Nat → Slot → Nat) (limit : Nat) (readOnly : Bool)
    (table count : Nat) (symbol : Nat → Slot → Nat) (initial : List ObjectLocation := [])
    (skip : Nat → Bool := fun _ => false) :
    Except String (List ObjectLocation) := do
  let f := v.format
  let mut reads := initial
  for j in [:count] do
    if skip j then continue
    let sym := symbol j
    let len := sym .fileSize
    let index := sym .link
    if sym .info % 16 != 1 || len == 0 || index == 0 then continue
    need (index != 0xffff) "extended symbol index requires an additional section binding"
    if index ≥ 0xff00 then continue
    let some owner := v.sections[index]? | throw "invalid object section index"
    if read f.sectionTable (v.shBase index) .flags &&& 2 == 0 then continue
    if readOnly && read f.sectionTable (v.shBase index) .flags &&& 1 != 0 then continue
    let addr := sym .value
    let contained := owner.addr ≤ addr && addr+len ≤ owner.addr+owner.file.len
    let wholeNote := wholeNoteRole && owner.kind == 7 && owner.file.len == len && sym .info / 16 == 0
    need ((contained || wholeNote) && addr+len ≤ limit) "object extends beyond its declared section"
    let file := if owner.kind == 8 then none else some ⟨owner.file.pos+(if contained then addr-owner.addr else 0),len⟩
    reads := ⟨table,j,file,⟨addr,len⟩⟩ :: reads
  return reads

def locations (wholeNoteRole : Bool) (v : View) (size : Nat) (read : Schema → Nat → Slot → Nat) (limit : Nat) (readOnly : Bool)
    (skip : Nat → Nat → Bool := fun _ _ => false) : Except String (List ObjectLocation) := do
  let f := v.format
  let mut reads := []
  for (tab,i) in v.sections.zipIdx do
    if tab.kind != 2 && tab.kind != 11 then continue
    need (tab.file.within size && tab.file.len%f.symbol.size == 0 &&
      read f.sectionTable (v.shBase i) .entrySize == f.symbol.size)
      "invalid symbol table in dependency spelling"
    reads ← rows (wholeNoteRole && tab.kind == 2) v read limit readOnly i (tab.file.len/f.symbol.size)
      (fun j => read f.symbol (tab.file.pos+j*f.symbol.size)) reads (skip i)
  return reads

def marker (read : Schema → Nat → Slot → Nat) (source : PathNameSource) (table row : Nat) : Bool := Id.run do
  let v := source.view
  let f := v.format
  let some tab := v.sections[table]? | return false
  let sym := read f.symbol (tab.file.pos+row*f.symbol.size)
  if sym .info % 16 != 1 || sym .info / 16 != 0 || sym .flags % 4 != 2 then return false
  if sym .link == 0 || sym .link ≥ 0xff00 || sym .fileSize == 0 then return false
  let some owner := v.sections[sym .link]? | return false
  if owner.kind != 6 || owner.addr != sym .value || !source.linked.any (fun role => role.extent == owner.file) then return false
  let area := Span.mk (sym .value) (sym .fileSize)
  if source.worlds.isEmpty then return area == ⟨owner.addr,owner.file.len⟩
  return source.worlds.all fun (_,roles) => roles.any (fun role => role.extent == area)

def markers (read : Schema → Nat → Slot → Nat) (source : PathNameSource) : List (Nat × Nat) := Id.run do
  let mut out := []
  for (tab,i) in source.view.sections.zipIdx do
    if tab.kind == 2 || tab.kind == 11 then
      for j in [:tab.file.len/source.view.format.symbol.size] do
        if marker read source i j then out := (i,j)::out
  return out

def acquire (size : Nat) (read : Schema → Nat → Slot → Nat) (source : PathNameSource) : Except String (List ObjectLocation) := do
  return (← locations true source.view size read (256^source.view.format.word) false
    (marker read source)).filter (·.file.isSome)

theorem rows_actual : rows whole v (v.format.field src) limit ro table count symbol initial skip =
    objectRowsAt whole v src limit ro table count symbol initial skip := rfl

theorem locations_actual : locations whole v src.size (v.format.field src) limit ro skip =
    objectLocationsAt whole v src limit ro skip := rfl

theorem marker_actual : marker (source.view.format.field src) source table row =
    MappedPathSet.structuredObject src source table row := rfl

theorem markers_actual : markers (source.view.format.field src) source =
    MappedPathSet.structuredObjects src source := rfl

theorem acquire_actual : acquire src.size (source.view.format.field src) source =
    MappedPathSet.pathObjects src source := rfl

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.acquire_actual
