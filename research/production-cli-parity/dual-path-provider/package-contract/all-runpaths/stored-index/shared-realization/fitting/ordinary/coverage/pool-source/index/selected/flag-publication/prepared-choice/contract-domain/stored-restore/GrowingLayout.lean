import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace StoredPolicy

/-- Coordinates are elected on the original. A sole FORCE row grows beyond its
exclusive physical interval and its original spelling. -/
def grownFile (e : ElfFile) (rows : Array DynEntry) (pool : StringTable) (i lo hi : Nat) (raw : ByteArray) :=
  let bytes := rewritePathRange pool.bytes lo hi raw
  let dyn := rows.mapIdx fun j d => if j==i then {tag:=DynTag.rpath,value:=bytes.size.toUInt64} else d
  let strings := ((StringTable.mk bytes).appendPathBytes raw).toTable
  Adapter.applyOpt (Adapter.applyOpt e e.dynamicIdx (some dyn) .dynamic) e.dynstrIdx (some strings) .strtab

/-- The candidate is the existing ordinary layout applied to the declared source
update. No parse, validation, or observation of the emitted bytes is assumed. -/
theorem ordinaryGrows (poolOK : requirePathPool src e=.ok ())
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF)=false)
    (rowSet : e.dynamic=some rows) (poolSet : e.dynstr=some pool)
    (elect : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd false=(some i,none))
    (rowAt : rows[i]?=some row) (spelling : pool.lookup row.value.toNat=some old)
    (dt : (e.dynamicIdx.bind (e.sections[·]?)).isSome) (ds : (e.dynstrIdx.bind (e.sections[·]?)).isSome)
    (validated : Adapter.ofElfFile e=.ok v)
    (slot : (exclusiveSlotAt? src e v row none (some raw)).map Prod.fst=some (lo,hi))
    (grows : old.size<raw.size) (capacity : hi-lo<raw.size)
    (holes : ((FileTrailer.split src e).holes.filter (FileTrailer.hasData src)).isEmpty=true)
    (carriers : (e.phdrs.filter (fun p => pathOpaqueProgram p && e.sections.any (pathOpaqueCarrier · p))).isEmpty=true) :
    replaceMultiplePathsBytes {forceRpath:=true} src e raw =
      .ok (.bytes (encodeEditWith none e (grownFile e rows pool i lo hi raw))) := by
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  obtain ⟨dyn,hd⟩ := Option.isSome_iff_exists.mp dt
  obtain ⟨str,hs⟩ := Option.isSome_iff_exists.mp ds
  have ne : (old==raw)=false := beq_eq_false_iff_ne.mpr (fun eq => by subst old; omega)
  have noFit : ¬raw.size≤hi-lo := by omega
  cases hit : exclusiveSlotAt? src e v row none (some raw) with
  | none => simp [hit] at slot
  | some pair =>
    obtain ⟨⟨a,b⟩,cert⟩ := pair
    simp only [hit,Option.map_some,Option.some.injEq,Prod.mk.injEq] at slot
    obtain ⟨rfl,rfl⟩ := slot
    simp [replaceMultiplePathsBytes,poolOK,withVersionPath,noDefs,rowSet,poolSet,elect,rowAt,spelling,
      hd,hs,ne,validated,hit,noFit,Except.mapError,encodePathEditWith,holes,carriers,grownFile,
      bind,Except.bind,pure,Except.pure]
end StoredPolicy
