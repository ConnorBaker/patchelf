import Realized
open Patchelf Elf Encoder ClassView MappedPathSet CLI
namespace OriginalField

attribute [local irreducible] pathNameSource ResolutionCache.cacheOwner validateImageSections MappedPathSet.supported MappedPathSet.cleanup MappedPathSet.check PathOccurrences.check parse ownedSectionSymbols keepsPathSuffix
private theorem okBind {α β} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
/-- A mover uses only the callback at the role freshly elected on the original. -/
theorem atOriginal (src raw : ByteArray) (e : ElfFile) (s : PathNameSource) (old : pathNameSource src = .ok (some s))
    (f g : PathNameSource → Except String ByteArray) (atSource : f s = g s) :
    moveOrdinaryPoolUsing src e raw f true false = moveOrdinaryPoolUsing src e raw g true false := by
  simp only [moveOrdinaryPoolUsing,old,okBind,atSource]

attribute [local irreducible] moveOrdinaryPoolUsing placedStringPool editPathRows dynamicTableImage
theorem fresh (src raw : ByteArray) (e : ElfFile) (rows : Array DynEntry) (ds : StringTable)
    (i : Nat) (other : Option Nat) (rs : Array DynEntry) (clean : (e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone)
    (d : e.dynamic = some rows) (p : e.dynstr = some ds) (ne : ds.bytes.isEmpty = false)
    (miss : ds.findOffsetOf raw = none)
    (atPath : ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd true = (some i,other))
    (update : editPathRows src e ds rows i other raw ⟨.runpath,ds.bytes.size.toUInt64⟩=.ok rs) :
    separateOrdinaryPool {} src e raw false =
    moveOrdinaryPoolUsing src e raw (fun s => placedStringPool {} src e
      (dynamicTableImage e rs (some (ds.appendPathBytes raw).toTable)) s (some i)) true false := by
  simp only [separateOrdinaryPool,clean,if_true]
  simp [d,p,ne,miss,atPath,
    update,Except.mapError,Option.or]
  rfl

end OriginalField
