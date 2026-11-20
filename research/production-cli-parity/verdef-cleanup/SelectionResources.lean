import VerdefSelect
import RangeReads
namespace Patchelf.Research.VerdefPath
open Elf ClassView

structure Selection (a : Input) where
  ns : ClassView.Section
  defs : ClassView.Section
  di : Fin a.v.segments.size
  count : Nat

/-- Geometry and source observations for this fixed-span ELF64-LE DSO.
    Choosing a common source DYNAMIC extent is a supported realization profile.
    All row and string lookups here read the original file. -/
structure SelectionResources (a : Input) (src : ByteArray) (e : Selection a) : Prop where
  magic : src.extract 0 4 = Layout.magic
  wide : src[4]? = some 2
  little : src[5]? = some 1
  revision : src[6]? = some 1
  headerSize : 64 ≤ src.size
  headerClear : Apart ⟨0,64⟩ (a.window src)
  programClear : let f := Format.mk true false; let h := f.field src f.header 0
    ∀ i < h .phnum, Apart ⟨h .phoff+i*h .phentsize,f.program.size⟩ (a.window src)
  sectionClear : let f := Format.mk true false; let h := f.field src f.header 0
    ∀ i < h .shnum, Apart ⟨h .shoff+i*h .shentsize,f.sectionTable.size⟩ (a.window src)
  names : a.v.sections[a.v.names]? = some e.ns
  namesFit : e.ns.file.pos+e.ns.file.len ≤ src.size
  namesClear : Apart e.ns.file (a.window src)
  pht : Apart ⟨a.v.pht.pos,a.v.segments.size*a.v.format.program.size⟩ (a.window src)
  dynKind : a.dyn.kind = 6
  poolKind : a.pool.kind = 3
  linked : a.v.sections[a.dyn.link]? = some a.pool
  poolIndex : uniqueIndex a.v.sections (· == a.pool) "dynamic string pool" = .ok a.ds
  defIndex : uniqueIndex a.v.sections (·.kind == 0x6ffffffd) "GNU version-definition section" = .ok a.defs.index
  defSection : a.v.sections[a.defs.index]? = some e.defs
  dynamicIndex : uniqueIndex a.v.segments (·.kind == 2) "runtime DYNAMIC" = .ok e.di.val
  dynamicBacking : a.v.backing src a.dyn.addr a.dyn.file.len = .ok a.dyn.file
  origin : let p := a.v.format.field src a.v.format.program (a.v.phBase e.di)
    a.dyn.file = ⟨p .offset,p .fileSize⟩
  address : a.dyn.addr = a.v.format.field src a.v.format.program (a.v.phBase e.di) .address
  dynamicClear : Apart a.dyn.file (a.window src)
  coordinateAddress : coordinate a.active 5 = .ok a.pool.addr
  coordinateSize : coordinate a.active 10 = .ok a.pool.file.len
  count : versionDefinitionTagValue a.active 0x6ffffffd = .ok e.count
  poolAddress : versionDefinitionTagValue a.active 5 = .ok a.pool.addr
  poolSize : versionDefinitionTagValue a.active 10 = .ok a.pool.file.len
  defAddress : versionDefinitionTagValue a.active 0x6ffffffc = .ok e.defs.addr
  defBacking : a.v.backing src e.defs.addr e.defs.file.len = .ok e.defs.file
  defHeaderClear : Apart ⟨a.v.shBase a.defs.index,a.v.format.sectionTable.size⟩ (a.window src)
  defFits : e.defs.file.pos+e.defs.file.len ≤ src.size
  defClear : Apart e.defs.file (a.window src)
  rawNames : definitionNames a.v.format a.defs.rows e.count ⟨a.strings src⟩ = .ok a.defs.names

end Patchelf.Research.VerdefPath
