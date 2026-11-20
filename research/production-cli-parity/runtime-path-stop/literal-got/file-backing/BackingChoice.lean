import CopyBacking
import Patchelf.Elf.RuntimePathStop

namespace Patchelf.Research.BackingChoice
open Elf Elf.ClassView Elf.StoredNeeded Elf.ClassView.RuntimePathStop
private def finish (s : Span) := s.pos+s.len
private def inside (a b : Span) := decide (b.pos ≤ a.pos ∧ finish a ≤ finish b)
private def ceilDiv (n d : Nat) := (n+d-1)/d
def shifted (d : Nat) (s : Span) : Span := ⟨s.pos+d,s.len⟩
def fieldWord (f : Format) (field : Span) (x : Nat) : Span × ByteArray :=
  (field,encode f field.len x)
def scalarCells (f : Format) (t : Span) (rows : List StoredRunpath.Row) : Words :=
  let at_ := fun i k => f.dynamic.locate k (t.pos+i*f.dynamic.size)
  rows.zipIdx.flatMap (fun (r,i) => [fieldWord f (at_ i .tag) r.1,fieldWord f (at_ i .value) r.2]) ++
    [fieldWord f (at_ rows.length .tag) 0]

structure Placement where
  base : Nat
  fresh : Nat
  width : Nat
  dynamic : Span
  kept : List StoredRunpath.Row
  format : Format
  pointers : Words
  oldReads : List Span
  movedReads : List Span

def Placement.writes (p : Placement) := scalarCells p.format p.dynamic p.kept ++ p.pointers

private def stationary (schema : Schema) (base : Nat) (moved : Bool) : List Span :=
  schema.filterMap (fun (k,_) => if moved && k == .offset then none else some (schema.locate k base))

def placement (src : ByteArray) (page : Nat) : Except String Placement := do
  let r ← read src
  let v := r.head.v
  let f := v.format
  let t := r.head.runtime
  let kept := r.rows.filter DynamicRows.retained
  need (kept.length < r.rows.length) "no dynamic path to remove"
  need ([4096,16384,65536].contains page) "unregistered mapping granule"
  let owner ← uniqueIndex v.segments (fun p => p.kind == 1 && inside t p.file) "backing LOAD"
  let load := r.head.program owner
  let some seg := v.segments[owner]? | throw "missing LOAD"
  let rw := seg.file
  need (load .flags &&& 2 != 0 && load .memorySize == rw.len && rw.len != 0) "requires file-backed writable LOAD"
  let alignment := max page (load .alignment)
  need (alignment % page == 0 && (load .alignment == 0 || alignment % load .alignment == 0) &&
    (rw.pos % alignment == load .address % alignment)) "incongruent source LOAD"
  let base := rw.pos/page*page
  let end_ := ceilDiv (finish rw) page*page
  need (base ≤ rw.pos && finish rw ≤ end_ && end_ ≤ src.size) "rounded source backing outside file"
  let delta := ceilDiv (src.size-base) alignment*alignment
  let fresh := base+delta
  need (src.size ≤ fresh && end_+delta < 2^64) "fresh backing outside ELF64"
  let mut writes := []
  let mut oldReads := [v.ehdr]
  let mut movedReads := [⟨base,t.pos-base⟩, ⟨finish t,end_-finish t⟩]
  for (p,i) in v.segments.toList.zipIdx do
    let moved := i == owner || p.kind == 2 || p.kind == 0x6474e552
    oldReads := stationary f.program (v.phBase i) moved ++ oldReads
    if moved then
      need (inside p.file rw && r.head.program i .address == load .address + (p.file.pos-rw.pos))
        "program coordinates outside LOAD"
      writes := fieldWord f (f.program.locate .offset (v.phBase i)) (p.file.pos+delta) :: writes
    else if p.kind != 1 then oldReads := p.file :: oldReads
  for (s,i) in v.sections.toList.zipIdx do
    let alloc := r.head.sectionRow i .flags &&& 2 != 0
    let moved := alloc && s.file.len != 0 && inside s.file rw
    oldReads := stationary f.sectionTable (v.shBase i) moved ++ oldReads
    if s.kind == 6 && s.file.pos == t.pos then need moved "linked dynamic lacks mapped backing"
    if s.kind != 8 then oldReads := s.file :: oldReads
    if moved then
      need (s.kind != 8 && s.addr == load .address + (s.file.pos-rw.pos)) "section coordinate differs"
      writes := fieldWord f (f.sectionTable.locate .offset (v.shBase i)) (s.file.pos+delta) :: writes
      if s.kind != 6 then movedReads := s.file :: movedReads
    else
      need (!(alloc && s.file.overlaps rw)) "partially contained section"
  need (r.head.dyn.file.pos == t.pos && r.head.dyn.file.len == t.len && inside t rw) "split dynamic bounds"
  let dyn := shifted delta t
  return ⟨base,fresh,end_-base,dyn,kept,f,writes,oldReads,movedReads⟩

def Placement.support (p : Placement) :=
  p.oldReads ++ p.movedReads.map (shifted (p.fresh-p.base))
def Placement.backing (p : Placement) (src : ByteArray) := CopyBacking.copy src p.fresh p.base p.width

def Placement.fits (p : Placement) (src : ByteArray) : Prop :=
  src.size ≤ p.fresh ∧ p.base+p.width ≤ src.size ∧
  (∀ w ∈ p.writes, w.1.pos+w.1.len ≤ p.fresh+p.width ∧ w.1.len = w.2.size ∧
    ∀ i : Fin w.2.size, assigned p.writes (w.1.pos+i.val) = some w.2[i.val]) ∧
  (∀ s ∈ p.support, s.pos+s.len ≤ p.fresh+p.width ∧
    ∀ w ∈ p.writes, s.len = 0 ∨ w.1.pos+w.1.len ≤ s.pos ∨ s.pos+s.len ≤ w.1.pos)

instance (p : Placement) (src : ByteArray) : Decidable (p.fits src) := by unfold Placement.fits; infer_instance

def Placement.rowFits (p : Placement) : Prop :=
  p.dynamic.within (p.fresh+p.width) ∧ p.dynamic.len % p.format.dynamic.size = 0 ∧
  p.kept.length < p.dynamic.len/p.format.dynamic.size ∧
  ∀ r ∈ p.kept, r.1 ≠ 0 ∧ r.1 < 256^p.format.word ∧ r.2 < 256^p.format.word

instance (p : Placement) : Decidable p.rowFits := by unfold Placement.rowFits; infer_instance

def Placement.output (p : Placement) (src : ByteArray) := emit (p.backing src) p.writes

def remove (src : ByteArray) (page : Nat) : Except String ByteArray := do
  let p ← placement src page
  if p.rowFits ∧ p.fits src then return p.output src else throw "file coordinate or retained byte overlap"

theorem useful (selected : placement src page = .ok p) (rows : p.rowFits) (fits : p.fits src) :
    remove src page = .ok (p.output src) := by simp [remove,selected,rows,fits,bind,Except.bind,pure,Except.pure]

end Patchelf.Research.BackingChoice
