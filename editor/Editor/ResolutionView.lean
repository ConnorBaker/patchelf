import Editor.Section
import Editor.AreaQuery

namespace Editor.ResolutionNote

open Header (Area Entry Format)
open Acquisition
abbrev E := Except String
def sectionName := ".note.nixos.ldcache".toUTF8
def owner := "NixOS\x00".toUTF8
def noteType := 0x63a86cb6
def aligned (n a : Nat) := (n+a-1)/a*a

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

open Header (View tableSpec table check format)

def noteOrigins (size : Nat) (ps : Array Entry) (p : Entry) : E (List Area) := do
  unless p.file.len == p.extent do throw "partially file-backed runtime note"
  let worlds := Header.pageSizes.filter (Header.compatible ps)
  if worlds.isEmpty then throw "no compatible note page size"
  worlds.mapM fun page => do
    let some pos := ps.findSome? (fun l =>
      let off := p.va+l.file.pos-l.va
      if l.kind == 1 && p.va+l.file.pos ≥ l.va && off+p.file.len ≤ size &&
          Header.filePagesWith ps page (fun fl => fl &&& 4 != 0) off p.va p.file.len then some off else none)
      | throw "unmapped runtime note"
    return ⟨pos,p.file.len⟩

def mappedNotes (src : ByteArray) (ps : Array Entry) (p : Entry) : E (List ByteArray) :=
  return (← noteOrigins src.size ps p).map (·.bytes src)

private def noteEntries (head : ByteArray) (size : Nat) (pg : Bool) : Reading (Array Entry) := do
  let t ← liftExcept (tableSpec head pg)
  let raw ← fetch ⟨t.pos,t.stride*t.count⟩
  let tableView : View := ⟨size,fun i j => raw.extract (i-t.pos) (j-t.pos)⟩
  return (← liftExcept (table tableView head pg)).2

/-- Trace the actual section, segment and page-selected NOTE observations. -/
def reading (size : Nat) : Reading Views := do
  let head ← fetch ⟨0,64⟩
  liftExcept (check head)
  let f := format head
  let ss ← noteEntries head size false
  let labels ← liftExcept (Section.stringTable head ss)
  let scope : Section.Scope := (ss,← fetch labels.file)
  let named ← (← liftExcept (scope.lookup? sectionName)).mapM fun s => do
    return (scan f (← fetch s.file) 4 true).1.head?
  let ps ← noteEntries head size true
  let mut runtime := []
  for p in ps do
    if p.kind != 4 || p.extent == 0 || !covered ps p ||
      (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then continue
    let data ← (← liftExcept (noteOrigins size ps p)).mapM fetch
    let readings := data.map fun b => (scan f b p.alignment).1
    let some first := readings.head? | throw "no compatible note page size"
    unless readings.all (· == first) do throw "ambiguous mapped resolution note"
    runtime := runtime ++ first
  if runtime.head?.any (!validDescriptor ·) then throw "a resolution cache note is already present with an invalid descriptor"
  return ⟨named,runtime⟩

def inspect (src : ByteArray) : E Views := (reading src.size).run.run src

/-- Only the ELF readers establish note presence. A literal match alone is inconclusive. -/
def marked (b : ByteArray) : Bool := Id.run do
  for i in [:b.size] do
    if (b[i]! == 78 && b.extract i (i+6) == owner) ||
       (b[i]! == 46 && b.extract i (i+sectionName.size+1) == sectionName.push 0) then
      return (inspect b).toOption.all fun v => v.named.isSome || !v.runtime.isEmpty
  return false

end Editor.ResolutionNote
