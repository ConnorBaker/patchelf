import TypedNames
open Patchelf Elf ClassView MappedPathSet CLI
namespace DefinedPool

def reassign (rows : Array DynEntry) (i : Nat) (row : DynEntry) :=
  rows.mapIdx fun j d => if j=i then row else d

attribute [local irreducible] placedStringPool moveOrdinaryPoolUsing dynamicTableImage

/-- The real separate branch takes this typed image on a fresh spelling and one
selected path, with no second old path to inspect. The callback receives the
same image on all page worlds. -/
theorem single (src raw : ByteArray) (opts : Options) (e : ElfFile) (rows : Array DynEntry)
    (ds : StringTable) (i : Nat)
    (noCache : (e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone=true)
    (d : e.dynamic=some rows) (p : e.dynstr=some ds) (nz : ds.bytes.isEmpty=false)
    (fresh : ds.findOffsetOf raw=none)
    (onlyPath : ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd false=(some i,none)) :
    separateOrdinaryPool opts src e raw true =
    moveOrdinaryPoolUsing src e raw (fun s => placedStringPool opts src e
      (dynamicTableImage e (reassign rows i ⟨.rpath,ds.bytes.size.toUInt64⟩)
        (some (chosenPool ds raw))) s (some i)) true true := by
  simp only [separateOrdinaryPool,noCache,if_true,d,p,nz,Bool.false_eq_true,if_false,
    Bool.not_true,onlyPath,fresh,chosenPool,editPathRows,Option.filterM,reassign]
  simp [Except.mapError,Option.or]
  rfl
end DefinedPool
