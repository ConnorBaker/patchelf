module

public import Patchelf.Elf.ClassView

@[expose] public section
namespace Patchelf.Elf.ClassView

structure LoadPages where
  fileVA : Span
  fileBase : Nat
  zeroVA : Span
  readable : Bool
  hasFile : Bool

def loadPages (page : Nat) (p : Slot → Nat) : LoadPages :=
  let down := fun n => n/page*page
  let up := fun n => (n+page-1)/page*page
  let va := p .address
  let dataEnd := va+p .fileSize
  let memEnd := va+p .memorySize
  let start := down va
  let zeroStart := if p .fileSize == 0 then start else dataEnd
  ⟨⟨start,up dataEnd-start⟩,down (p .offset),
    ⟨zeroStart,if memEnd > dataEnd then up memEnd-zeroStart else 0⟩,
    p .flags &&& 4 != 0,p .fileSize != 0⟩

/-- Evaluate an ordered page mapping on an interval. A full file-backed map
    establishes an origin even after an earlier conflicting map. Partial maps
    must agree with that origin. Zero fill includes the possible final-page
    tail and therefore conservatively refuses some untouched padding. -/
def pageOrigin (layers : List LoadPages) (window : Span) : Option Nat :=
  layers.foldl (init := none) fun origin layer => Id.run do
    if layer.zeroVA.overlaps window then return none
    let f := layer.fileVA
    if !f.overlaps window then return origin
    if !layer.readable then return none
    if layer.hasFile && f.pos ≤ window.pos && window.pos+window.len ≤ f.pos+f.len then
      return some (layer.fileBase+window.pos-f.pos)
    return origin.filter fun o => o+f.pos == layer.fileBase+window.pos

/-- Source of one readable byte after applying the LOADs in program order.
A later mapping shadows the earlier one, including within page padding. -/
inductive InitialByte where
  | missing
  | zero
  | file (offset : Nat)

def initialByte (layers : List LoadPages) (addr : Nat) : InitialByte :=
  layers.foldl (init := .missing) fun prev layer =>
    if layer.zeroVA.overlaps ⟨addr,1⟩ then
      if layer.readable then .zero else .missing
    else if layer.hasFile && layer.fileVA.overlaps ⟨addr,1⟩ then
      if layer.readable then .file (layer.fileBase+addr-layer.fileVA.pos) else .missing
    else prev

/-- Linux passes the last LOAD covering the first file byte of the PHT to
    the main program. A missing match leaves the link address at zero. -/
def mainPhtAddress (pht : Span) (loads : List (Slot → Nat)) : Nat :=
  (loads.findSomeRev? fun p =>
    if p .offset ≤ pht.pos && pht.pos < p .offset+p .fileSize then
      some (p .address+(pht.pos-p .offset)) else none).getD 0

/-- glibc uses the last explicit PHDR. Zero triggers the first complete,
    nonzero rounded LOAD projection, otherwise glibc copies the file table. -/
def glibcPhtAddress (pht : Span) (rows : List (Slot → Nat)) (layers : List LoadPages) : Option Nat :=
  let explicit := (rows.findSomeRev? (fun p => if p .kind == 6 then some (p .address) else none)).getD 0
  if explicit != 0 then some explicit else layers.findSome? fun l =>
    let va := l.fileVA.pos+(pht.pos-l.fileBase)
    if l.fileBase ≤ pht.pos && pht.pos+pht.len ≤ l.fileBase+l.fileVA.len && va != 0 then some va else none

/-- Resolve addresses selected from the active PHT. A heap copy has the
file table's origin; a mapped table must have one complete file backing. -/
def phtOrigins (pht : Span) (layers : List LoadPages) (targets : List (Option Nat)) :
    Except String (List Nat) :=
  targets.mapM fun addr => match addr with
    | none => pure pht.pos
    | some va => do
      let some atFile := pageOrigin layers ⟨va,pht.len⟩ | throw "runtime program table has conflicting page backing"
      pure atFile

end Patchelf.Elf.ClassView
