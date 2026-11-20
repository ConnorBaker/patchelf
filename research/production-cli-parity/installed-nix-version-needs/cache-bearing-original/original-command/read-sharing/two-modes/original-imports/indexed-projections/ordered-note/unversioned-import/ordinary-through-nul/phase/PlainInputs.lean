import PlainForce
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
open ResolutionCache.Phases
namespace PlainForce
private def observed (x : Except ε α) : Option {v // x = .ok v} :=
  match x with | .ok v => some ⟨v,rfl⟩ | .error _ => none

def acquire (src text : ByteArray) (e : ElfFile) : Option (Plan src text e) := do
  let rows ← e.dynamic.attach
  let pool ← e.dynstr.attach
  let i ← ((finalTagIndex rows.val .runpath).orElse (fun _ => finalTagIndex rows.val .rpath)).attach
  let row ← (rows.val[i.val]?).attach
  let old ← (pool.val.lookup row.val.value.toNat).attach
  let dyn ← (e.dynamicIdx.bind (e.sections[·]?)).attach
  let strings ← (e.dynstrIdx.bind (e.sections[·]?)).attach
  let v ← observed (Adapter.ofElfFile e)
  let ⟨((lo,hi),none),hs⟩ ← (exclusiveSlotAt? src e v.val row.val none (some text)).attach | none
  let ⟨(),hp⟩ ← observed (requirePathPool src e)
  if h : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false ∧
      (old.val == text) = false ∧ text.size ≤ hi-lo then
    return ⟨v.val,rows.val,pool.val,i.val,lo,hi,row.val,old.val,dyn.val,strings.val,hp,h.1,rows.property,
      pool.property,i.property,row.property,old.property,dyn.property,strings.property,h.2.1,v.property,hs,h.2.2⟩
  none

end PlainForce
