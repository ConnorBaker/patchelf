import LayoutTable
import SourceLayout
open Patchelf Elf Encoder ClassView CLI
namespace StoredPolicy

attribute [local irreducible] encodeEditWith grownFile selectedTable requirePathPool
  Adapter.ofElfFile FileTrailer.split exclusiveSlotAt? ShrinkPath.occurrences
  StringTable.lookup replaceMultiplePathsBytes
private theorem marked_ok {x : Except String α} (h : x=.ok a) :
    StoredNeeded.marked x=.ok ⟨a,h⟩ := by cases h; rfl
private theorem stored_ok {x : Option α} (h : x=some a) :
    StoredNeeded.stored x=.ok ⟨a,h⟩ := by cases h; rfl
private theorem demand_ok {p : Prop} [Decidable p] (h : p) (msg : String) :
    I386Image.demand p msg=.ok ⟨h⟩ := by simp [I386Image.demand,h]
/-- Elect the typed ordinary layout on the original, without constructing its proposed file. -/
def originalTable (src raw : ByteArray) (e : ElfFile) : Except String
    {t : ElfFile // (sourceLayout src raw e).map (fun q => q.val.1)=.ok (encodeBody t)} := do
  let ⟨(),ok⟩ ← StoredNeeded.marked ((requirePathPool src e).mapError reprStr)
  let ⟨v,adapt⟩ ← StoredNeeded.marked ((Adapter.ofElfFile e).mapError reprStr)
  let ⟨rows,rs⟩ ← StoredNeeded.stored e.dynamic
  let ⟨pool,ps⟩ ← StoredNeeded.stored e.dynstr
  match elect : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd false with
  | (some i,none) =>
    let ⟨row,r⟩ ← StoredNeeded.stored rows[i]?
    let ⟨old,spelling⟩ ← StoredNeeded.stored (pool.lookup row.value.toNat)
    let ⟨(lo,hi),slot⟩ ← StoredNeeded.stored ((exclusiveSlotAt? src e v row none (some raw)).map Prod.fst)
    let ⟨good⟩ ← I386Image.demand
      (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF)=false ∧
       (e.dynamicIdx.bind (e.sections[·]?)).isSome ∧ (e.dynstrIdx.bind (e.sections[·]?)).isSome ∧
       old.size<raw.size ∧ hi-lo<raw.size ∧
       ((FileTrailer.split src e).holes.filter (FileTrailer.hasData src)).isEmpty=true ∧
       (e.phdrs.filter fun p => pathOpaqueProgram p && e.sections.any (pathOpaqueCarrier · p)).isEmpty=true)
      "expected growing unconstrained ordinary layout"
    let t := selectedTable e (grownFile e rows pool i lo hi raw)
    return ⟨t,by
      simp only [sourceLayout,marked_ok ok,marked_ok adapt,stored_ok rs,stored_ok ps,bind,Except.bind]
      split
      next j h =>
        obtain rfl : i=j := (Option.some.inj (Prod.mk.inj (elect.symm.trans h)).1)
        simp only [stored_ok r,stored_ok spelling,stored_ok slot,demand_ok good,
          pure,Except.pure,Except.map,t,selectedTable_eq]
      next h => simp_all⟩
  | _ => throw "expected a single elected FORCE row"

end StoredPolicy
