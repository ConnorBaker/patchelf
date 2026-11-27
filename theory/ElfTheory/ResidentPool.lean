import ElfTheory.Removal
import Editor.SectionSymbols

namespace ElfTheory.ResidentPool
open Editor Editor.Header

deriving instance DecidableEq for Area, Entry

/-- The last retained section by original file offset, with directory order
    breaking ties exactly as in a stable sort. -/
def terminal (ss : Array Entry) (pool : Entry) : Option Entry :=
  ((ss.toList.drop 1).filter (·.base != pool.base)).reverse.maxOn? (·.file.pos)

def pool? (o : Removal.Original src anyFormat) := do
  let g := o.root
  let p ← g.sections[g.named.info]?
  let [sym] := g.sections.toList.filter (fun (s : Entry) => s.kind == 11) | none
  guard (p.kind == 3 && p.file == g.strings && p.file == g.linked && p.file.stop ≤ src.size &&
    sym.info == g.named.info && NeededRead.values o.rows 6 == [sym.va] &&
    NeededRead.values o.rows 5 == [p.va] && NeededRead.values o.rows 10 == [p.file.len] &&
    ((NeededRead.mapped g.programs p.va p.file.len g.pages).run.run src).toOption == some p.file)
  return p

def directoryAreas? (src : ByteArray) := do
  let tables ← [true,false].mapM fun pg => do
    let t ← (tableSpec src pg).toOption
    return Area.mk t.pos (t.stride*t.count)
  return Area.mk 0 (format src).headerSize :: tables

/-- Reserve declared file ranges and every effective original backing of
    their allocated virtual payloads, including differently mapped aliases. -/
def occupied? (src : ByteArray) (g : Removal.Roots) (dirs : List Area) : Option (List Area) := do
  let mut spans := dirs
  let mut memory := []
  for (s : Entry) in g.sections do
    if s.kind != 8 then spans := s.file :: spans
    if (← (g.f.read src (s.base+8) g.f.width).toOption) &&& 2 != 0 then
      memory := ⟨s.va,s.extent⟩ :: memory
  for p in g.programs do
    if p.kind != 1 then
      spans := p.file :: spans
      memory := ⟨p.va,p.extent⟩ :: memory
  return unionAreas (spans ++ fileReaders g.programs memory)

def operand (tag old va size : Nat) :=
  if tag == 5 then va else if tag == 10 then size else old

def foreignSegments (g : Removal.Roots) :=
  g.programs.toList.filterMap fun s => if [1,6].contains s.kind then none else some s.file

/-- Bind the indexed section and its section-symbol consumers to one physical pool. -/
def metadata? (src : ByteArray) (g : Removal.Roots) (pool : Entry) (pos va width : Nat)
    (directories : List Area) : Option (Writes × Writes) := do
  let f := g.f
  let syms ← (Dynamic.sectionSymbolFields src g.sections pool g.named.info va width
    (directories ++ foreignSegments g)).toOption
  return ([f.putWord pool.base (f.rowOffset false) pos, f.putWord pool.base (f.rowAddress false) va,
    f.putWord pool.base (f.rowSize false) width],syms)

structure At (src : ByteArray) (ps : Array Entry) (idx pos len : Nat) where
  load : Entry
  selected : ps[idx]? = some load
  inside : load.file.covers ⟨pos,len⟩
  mapped : ((NeededRead.mapped ps (load.va+(pos-load.file.pos)) len).run.run src).toOption = some ⟨pos,len⟩

def At.va (a : At src ps idx pos len) := a.load.va+(pos-a.load.file.pos)

def at? (src : ByteArray) (ps : Array Entry) (idx pos len : Nat) : Option (At src ps idx pos len) := do
  let ⟨load,elected⟩ ← ps[idx]?.attach
  if fits : load.file.covers ⟨pos,len⟩ then
    if mapped : ((NeededRead.mapped ps (load.va+(pos-load.file.pos)) len).run.run src).toOption = some ⟨pos,len⟩ then
      return ⟨load,elected,fits,mapped⟩
  none

def eligible (src : ByteArray) (l : Entry) :=
  l.kind == 1 && l.info &&& 6 == 4 && l.file.len ≤ l.extent && l.file.stop ≤ src.size

structure Room where
  window : Area
  occupied : List Area

def room? (src : ByteArray) (g : Removal.Roots) (pool : Entry) (idx : Nat) : Option Room := do
  let load ← g.programs[idx]?
  let last ← terminal g.sections pool
  guard (eligible src load && last.kind != 0 && last.kind != 8 && last.file.len > 0)
  let window : Area := ⟨load.file.pos,min load.file.stop last.file.pos-load.file.pos⟩
  return ⟨window,← occupied? src g (← directoryAreas? src)⟩

end ElfTheory.ResidentPool
