import GrowingLayout
import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf ClassView CLI
namespace StoredPolicy

private theorem undo {x : Except α β} (h : (x.mapError f)=.ok a) : x=.ok a := by cases x <;> simp_all [Except.mapError]

/-- A witness of the real FORCE-growing writer from original resource acquisition.
It records the elected row and exclusive range to expose the admitted layout. -/
def sourceLayout (src raw : ByteArray) (e : ElfFile) : Except String
    {v : ByteArray × Nat × Nat × Nat // replaceMultiplePathsBytes {forceRpath:=true} src e raw=.ok (.bytes v.1)} := do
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
    return ⟨(encodeEditWith none e (grownFile e rows pool i lo hi raw),i,lo,hi),by
      obtain ⟨defs,dt,ds,grow,cap,holes,carriers⟩ := good
      exact ordinaryGrows (undo ok) defs rs ps elect r spelling dt ds (undo adapt) slot grow cap holes carriers⟩
  | _ => throw "expected a single elected FORCE row"
end StoredPolicy
