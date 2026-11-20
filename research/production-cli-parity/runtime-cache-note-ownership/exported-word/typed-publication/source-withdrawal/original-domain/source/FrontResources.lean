import MappedWord
import WithdrawMeaning
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WithdrawInput
open CacheOmit
open Lean in
macro "omitPriv" m:ident t:ident : term => do
  let root := Name.str (Name.str (Name.str (Name.num (Name.str `_private m.getId.toString) 0) "Patchelf") "Research") "CacheOmit"
  return mkIdent (root ++ t.getId)
abbrev SourceWorld := Nat × List LoadPages × List Nat
def Numeric (src : ByteArray) (ws : Words) (v : View) (n o : Nat) : Prop :=
  ∀ i ∈ List.range v.segments.size, ∀ k ∈ DormantFrame.slots,
    ResolutionCache.Projection.field src ws v.format v.format.program (o+i*v.format.program.size) k =
      dropRow (RowAt v src o) n i k
def Record (src : ByteArray) (ws : Words) (f : Format) (n : Nat) (a : RuntimeNoteArea) : Prop :=
  ∃ rs, a.meanings f src = .ok rs ∧
    if a.segment = n then ∃ row, rs=[row] ∧ row.1 == nixCacheNoteType.toNat ∧ row.2.1 == nixCacheOwner
    else rs.all (fun r => !(r.1 == nixCacheNoteType.toNat && r.2.1 == nixCacheOwner)) ∧ Licensed src ws [a.area]
abbrev OriginalArea (src : ByteArray) (ws : Words) (v : View) (n : Nat) (world : SourceWorld) (o : Nat) :=
  (Span.mk o v.pht.len).within src.size = true ∧
  RowAt v src o n .kind = 4 ∧ Numeric src ws v n o ∧
  ∃ as, noteAreasIn v src.size (RowAt v src o) [world.2.1] = .ok as ∧ ∀ a ∈ as, Record src ws v.format n a
structure Geometry (src : ByteArray) (ws : Words) (n : Nat) where
  v : View
  u : View
  haveView : view src=.ok v
  haveTable : ResolutionCache.Projection.table src ws=.ok u
  big : 64 ≤ src.size
  widths : Licensed src ws []
  layout : u.format=v.format ∧ u.pht=v.pht ∧ u.segments.size=v.segments.size
  kind : RowAt v src v.pht.pos n .kind=4
  rows : Numeric src ws v n v.pht.pos
  worlds : List SourceWorld
  sourceWorlds : phtWorlds v (RowAt v src v.pht.pos) .both =.ok worlds
  areas : ∀ w ∈ worlds, ∀ o ∈ w.2.2, OriginalArea src ws v n w o
abbrev Ready (x : Except String α) := ∃ y, x=.ok y
theorem markedOK {x : Except String α} (h : x=.ok y) : marked x=.ok ⟨y,h⟩ := by cases h; rfl
theorem numericOK (h : Numeric src ws v n o) (perm : Licensed src ws []) :
    Ready (rowsMatch src ws v.format o v.segments.size (dropRow (RowAt v src o) n) perm) := by
  have good : (List.range v.segments.size).all fun i => DormantFrame.slots.all fun k =>
      ResolutionCache.Projection.field src ws v.format v.format.program (o+i*v.format.program.size) k ==
        dropRow (RowAt v src o) n i k := by
    exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun k hk => by rw [h i hi k hk]; simp
  simp only [rowsMatch,good,dif_pos]
  exact ⟨_,rfl⟩
end Patchelf.Research.WithdrawInput
