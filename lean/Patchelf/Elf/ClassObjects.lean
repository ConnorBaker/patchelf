module

public import Patchelf.Elf.ClassPlacement

@[expose] public section
namespace Patchelf.Elf.ClassView

structure ObjectLocation where
  table : Nat
  symbol : Nat
  file : Option Span
  memory : Span

/-- Interpret ordinary sized object definitions from the caller's elected symbol rows. -/
def objectRowsAt (wholeNoteRole : Bool) (v : View) (src : ByteArray) (limit : Nat) (readOnly : Bool)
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
    if f.field src f.sectionTable (v.shBase index) .flags &&& 2 == 0 then continue
    if readOnly && f.field src f.sectionTable (v.shBase index) .flags &&& 1 != 0 then continue
    let addr := sym .value
    let contained := owner.addr ≤ addr && addr+len ≤ owner.addr+owner.file.len
    let wholeNote := wholeNoteRole && owner.kind == 7 && owner.file.len == len && sym .info / 16 == 0
    need ((contained || wholeNote) && addr+len ≤ limit) "object extends beyond its declared section"
    let file := if owner.kind == 8 then none else some ⟨owner.file.pos+(if contained then addr-owner.addr else 0),len⟩
    reads := ⟨table,j,file,⟨addr,len⟩⟩ :: reads
  return reads

def objectRows (v : View) (src : ByteArray) (limit : Nat) (readOnly : Bool)
    (table count : Nat) (symbol : Nat → Slot → Nat) (initial : List ObjectLocation := [])
    (skip : Nat → Bool := fun _ => false) :
    Except String (List ObjectLocation) :=
  objectRowsAt false v src limit readOnly table count symbol initial skip

/-- Elect each ordinary sized, defined STT_OBJECT in an allocated section.
    A NOBITS owner contributes a memory interval and no file interval. -/
def objectLocationsAt (wholeNoteRole : Bool) (v : View) (src : ByteArray) (limit : Nat) (readOnly : Bool)
    (skip : Nat → Nat → Bool := fun _ _ => false) : Except String (List ObjectLocation) := do
  let f := v.format
  let mut reads := []
  for (tab,i) in v.sections.zipIdx do
    if tab.kind != 2 && tab.kind != 11 then continue
    need (tab.file.within src.size && tab.file.len%f.symbol.size == 0 &&
      f.field src f.sectionTable (v.shBase i) .entrySize == f.symbol.size)
      "invalid symbol table in dependency spelling"
    reads ← objectRowsAt (wholeNoteRole && tab.kind == 2) v src limit readOnly i (tab.file.len/f.symbol.size)
      (fun j => f.field src f.symbol (tab.file.pos+j*f.symbol.size)) reads (skip i)
  return reads

def objectLocationsWith (v : View) (src : ByteArray) (limit : Nat) (readOnly : Bool)
    (skip : Nat → Nat → Bool := fun _ _ => false) : Except String (List ObjectLocation) :=
  objectLocationsAt false v src limit readOnly skip

def objectLocations (v : View) (src : ByteArray) : Except String (List ObjectLocation) :=
  objectLocationsWith v src (2^32) false

def declaredObjectFiles (v : View) (src : ByteArray) : Except String (List Span) := do
  return (← objectLocations v src).filterMap (·.file)

/-- All-zero memory is represented by its extent. A final readable zero-fill
    covering the object eliminates work proportional to a large BSS symbol. -/
def objectPayload (v : View) (src : ByteArray) (layers : List LoadPages) (s : Span) :
    Except String (Nat × Option ByteArray) := do
  if let some page := layers.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s then
    if page.readable && page.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ page.zeroVA.pos+page.zeroVA.len then
      return (s.len,none)
  let bytes ← v.runtimeBytes (some layers) src s.pos s.len
  return (s.len,if bytes.data.all (· == 0) then none else some bytes)

abbrev ObjectValue := Nat × Nat × Option ByteArray × Nat × Option ByteArray

def objectValues (v : View) (src : ByteArray) (layers : List LoadPages) (objects : List ObjectLocation) :
    Except String (List ObjectValue) :=
  objects.mapM fun obj => do
    return (obj.table,obj.symbol,obj.file.map (·.bytes src),← objectPayload v src layers obj.memory)

/-- Only physical bytes reachable from a proposed write can disturb a mapped
    observation. An overlapped page may give that same address another origin. -/
def mappedObjectReads (layers : List LoadPages) (size : Nat) (objects fields : List Span) :
    Except String (List Span) := do
  let mut reads := []
  for span in fields do
    for layer in layers do
      for j in [:span.len] do
        let off := span.pos+j
        if layer.fileBase ≤ off && off < layer.fileBase+layer.fileVA.len then
          let va := layer.fileVA.pos+(off-layer.fileBase)
          if objects.any (fun r => r.pos ≤ va && va < r.pos+r.len) then
            if (← initialOffset layers size va) == some off then reads := ⟨off,1⟩ :: reads
  return reads

end Patchelf.Elf.ClassView
