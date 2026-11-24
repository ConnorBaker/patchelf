import Editor.Section

namespace Editor.ResolutionNote

open Header (Area Entry Format)
abbrev E := Except String
def sectionName := ".note.nixos.ldcache".toUTF8
def owner := "NixOS\x00".toUTF8
def noteType := 0x63a86cb6
def aligned (n a : Nat) := (n+a-1)/a*a

def stringTable (src : ByteArray) (sections : Array Entry) : E Entry := do
  let f := Header.format src
  let some names := sections[← f.read src (f.pick 50 62) 2]? | throw "invalid section name index"
  unless names.kind == 3 do throw "invalid section name table"
  return names

def section? (src name : ByteArray) : E (Option Entry) := do
  let (_,ss) ← Section.rows src false
  let names := (← stringTable src ss).file.bytes src
  for s in ss[1:] do
    if (← StringPool.lookup names s.nameIndex) == name then return some s
  return none

/-- Framed cache identities through a segment, and the first unconsumed byte. -/
def scan (f : Format) (bytes : ByteArray) (alignment : Nat) (namedHead := false) : List ByteArray × Nat := Id.run do
  let mut i := 0
  let mut records := []
  let a := max 4 alignment
  if a &&& (a-1) != 0 then return ([],0)
  for _ in [:bytes.size/12] do
    if i+12 > bytes.size then break
    let n := (f.read bytes i 4).toOption.getD 0
    let d := (f.read bytes (i+4) 4).toOption.getD 0
    let start := i+aligned (12+n) a
    if start+d > bytes.size then break
    if namedHead || ((f.read bytes (i+8) 4).toOption == some noteType && bytes.extract (i+12) (i+12+n) == owner) then
      records := bytes.extract start (start+d) :: records
    i := i+aligned (start-i+d) a
    if namedHead then break
  return (records.reverse,i)

structure Views where
  named : Option (Option ByteArray)
  runtime : List ByteArray
  deriving BEq, DecidableEq

def covered (ps : Array Entry) (p : Entry) : Bool :=
  ps.any fun l => l.kind == 1 && (Area.mk l.va l.extent).covers ⟨p.va,p.extent⟩

def validDescriptor (b : ByteArray) := b.size ≥ 2 && b.extract (b.size-2) b.size == ByteArray.mk #[0,0]

/-- The byte sequences a mapped PT_NOTE exposes in the admitted page worlds. -/
def mappedNotes (src : ByteArray) (ps : Array Entry) (p : Entry) : E (List ByteArray) := do
  unless p.file.len == p.extent do throw "partially file-backed runtime note"
  let worlds := Header.pageSizes.filter (Header.compatible ps)
  if worlds.isEmpty then throw "no compatible note page size"
  worlds.mapM fun page => do
    let some pos := ps.findSome? (fun l =>
      let off := p.va+l.file.pos-l.va
      if l.kind == 1 && p.va+l.file.pos ≥ l.va && off+p.file.len ≤ src.size &&
          Header.filePagesWith ps page (fun fl => fl &&& 4 != 0) off p.va p.file.len then some off else none)
      | throw "unmapped runtime note"
    return src.extract pos (pos+p.file.len)

/-- First field elects by section name. Second inventories mapped cache identities
    in PHT order. Each admitted page size must agree on those records. -/
def inspect (src : ByteArray) : E Views := do
  let f := Header.format src
  let named := (← section? src sectionName).map fun s => (scan f (s.file.bytes src) 4 true).1.head?
  let (_,ps) ← Section.rows src true
  let mut runtime := []
  for p in ps do
    if p.kind != 4 || p.extent == 0 || !covered ps p ||
      (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then continue
    let readings := (← mappedNotes src ps p).map fun b => (scan f b p.alignment).1
    let some first := readings.head? | throw "no compatible note page size"
    unless readings.all (· == first) do throw "ambiguous mapped resolution note"
    runtime := runtime ++ first
  if runtime.head?.any (!validDescriptor ·) then throw "a resolution cache note is already present with an invalid descriptor"
  return ⟨named,runtime⟩

end Editor.ResolutionNote
