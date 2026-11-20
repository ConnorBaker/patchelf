import Fields
import GrowthVersionWindow
import MappedWire
import ProgramBacking
import ShiftedRelocations
open Patchelf.Elf Encoder ClassView StoredNeeded
open Patchelf.Research.MappedWire Patchelf.Research.SonameAllocation
namespace FixedOrigin.Relocations
open Version
structure Program (dst : ByteArray) (v : View) where
  wire : ByteArray
  fields : ∀ i < v.segments.size, v.format.field dst v.format.program (v.phBase i) = ph v wire i

def program (q : Output dst) (v : View) : Except String (Program dst v) := do
  let ⟨fit⟩ ← ensure (v.pht.pos+v.pht.len ≤ q.size) "relocation PHT outside planned file"
  let ⟨width⟩ ← ensure (v.segments.size*v.format.program.size ≤ v.pht.len) "relocation PHT width"
  let ⟨wire,seen⟩ ← q.window v.pht
  return ⟨wire,ph_fields v dst wire (by simpa [q.bound] using fit) width seen⟩

theorem Program.backing (p : Program dst v) (q : Output dst) (va n : Nat) :
    v.backing dst va n = v.backingWith q.size (ph v p.wire) va n :=
  planned_backing v dst q.size _ q.bound p.fields va n

def rows (q : Output dst) (v : View) (s : Span) : Except String
    {rs : Array (Nat × Nat) // v.format.rows dst s = .ok rs} := do
  let ⟨fit⟩ ← ensure (s.pos+s.len ≤ q.size) "relocation DYNAMIC outside planned file"
  let ⟨wire,seen⟩ ← q.window s
  let rs ← v.format.rows wire ⟨0,wire.size⟩
  let stride := v.format.dynamic.size
  let field := fun i k => v.format.field wire v.format.dynamic (i*stride) k
  let ⟨shape⟩ ← ensure (s.len%stride=0 ∧ rs.size<s.len/stride) "relocation DYNAMIC capacity"
  let ⟨active⟩ ← ensure (∀ i : Fin rs.size, rs[i].1≠0 ∧ field i .tag=rs[i].1 ∧ field i .value=rs[i].2)
    "relocation planned rows"
  let ⟨stop⟩ ← ensure (field rs.size .tag=0) "relocation planned stop"
  have fld (i : Nat) (h : i ≤ rs.size) (k : Slot) :
      v.format.field dst v.format.dynamic (s.pos+i*stride) k = field i k := by
    have cap := Nat.le_trans (Nat.mul_le_mul_right stride (show i+1 ≤ s.len/stride by omega)) (Nat.div_mul_le_self s.len stride)
    have eq := fieldExtract v.format dst v.format.dynamic s.pos s.len (i*stride) k
      (by simpa only [Nat.add_mul,Nat.one_mul] using cap)
    change _ = v.format.field wire v.format.dynamic (i*stride) k
    rw [eq,←seen]
    rfl
  return ⟨rs,DynamicRows.decode_rows v.format dst s rs (by simpa [Span.within,q.bound] using fit)
    shape.1 shape.2 (fun i => ⟨(active i).1,(fld i (Nat.le_of_lt i.isLt) _).trans (active i).2.1,
      (fld i (Nat.le_of_lt i.isLt) _).trans (active i).2.2⟩) ((fld _ (Nat.le_refl _) _).trans stop)⟩
end FixedOrigin.Relocations
