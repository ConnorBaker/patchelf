import Intervals
import Insertion
namespace Patchelf.Research.ProductionInsertion
open Elf CLI

/-- Source resources for the checked zero-advance realization. This describes
the ordinary validating source and the two changed section extents. -/
structure SourceGeometry (src : ElfFile) (g : Growth src) : Prop where
  loadable : src.IsLoadable
  table : src.shdrSectionDisjoint
  covered : src.sectionFileInSomePtLoad
  room : g.Room
  free : g.Free
  dyn : src.dynamicIdx ≠ some g.pool.val
  interp : src.interpIdx ≠ some g.pool.val

/-- Typed parsed field correspondence required from the byte producer. No
validation result, interval check, or LOAD witness concerning dst is assumed. -/
structure EmittedGeometry (src dst : ElfFile) (g : Growth src) : Prop where
  rows : g.Binding dst
  table : dst.header.shoff = src.header.shoff
  interp : dst.interpIdx = src.interpIdx

theorem passes (src : ElfFile) (dst : ParsedElf) (g : Growth src) (s : SourceGeometry src g)
    (wire : EmittedGeometry src dst.elf g) : validateElfFile dst.elf = .ok () := by
  obtain ⟨dyn,interp⟩ := g.agreements wire.rows s.dyn wire.interp s.interp
    s.loadable.pt_dynamic_agrees s.loadable.pt_interp_agrees
  apply (validate_iff dst.elf).mpr
  exact ⟨⟨dst.isValid,g.disjoint wire.rows s.free s.loadable.sections_nonoverlapping,interp,dyn,
    g.congruence wire.rows s.loadable.segment_congruent⟩,
    g.tableDisjoint wire.rows s.free wire.table s.table,g.coverage s.room wire.rows s.covered⟩

theorem publish_with_geometry (src dst : ByteArray) (s : String) (dest : Option String) (files : Array String)
    (opts : Options) (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (old new : ParsedElf) (source : parse src = .ok old) (decoded : parse dst = .ok new)
    (g : Growth old.elf) (resources : SourceGeometry old.elf g) (wire : EmittedGeometry old.elf new.elf g)
    (candidate : ClassView.setClassPath src s.toUTF8 opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst) :
    flagFile (request s dest files) opts path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishFlagFile (request s dest files) opts path src dst) w₁ := by
  apply publish_insertion src dst s dest files opts path w₀ w₁ read _ _ candidate
  · rw [source]; rfl
  · simp only [validateBytes,decoded,passes old.elf new g resources wire]; rfl

end Patchelf.Research.ProductionInsertion
