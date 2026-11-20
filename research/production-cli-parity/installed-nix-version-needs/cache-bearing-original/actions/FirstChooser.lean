import ConversionSource
import OldFlags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases

private def witness (x : Except String α) : Option {v // x=.ok v} :=
  match x with | .ok v => some ⟨v,rfl⟩ | .error _ => none

def conversion (src text : ByteArray) : Option (Conversion src text) := do
  let ⟨v,hv⟩ ← witness (view src)
  let ⟨dyn,hd⟩ ← witness (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← witness (v.section src ".dynstr")
  let ⟨ds,hs⟩ ← witness (uniqueIndex v.sections (· == pool) "string pool")
  let ⟨dy,hy⟩ ← witness (uniqueIndex v.sections (· == dyn) "DYNAMIC")
  let ⟨active,ha⟩ ← witness (v.format.rows src dyn.file)
  let ⟨i,hi⟩ ← witness (replacementRow active ⟨pool.file.bytes src⟩ none text)
  let field := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size)
  let some ⟨old,ho⟩ := ((StringTable.mk (pool.file.bytes src)).lookup (field .value)).attach | none
  let ⟨refs,hr⟩ ← witness (v.dynamicStrings src)
  if hx : (field .tag == 15)=false ∧ (v.i386Pages src).isSome=false ∧
      (refs.any fun (t,_) => t==15 || t==29)=true ∧ appendedPath refs 15 text=false then
    return ⟨v,dyn,pool,ds,dy,i,active,old,refs,hv,hd,hp,hs,hy,ha,hi,ho,hx.1,hx.2.1,hr,hx.2.2.1,hx.2.2.2⟩
  none

theorem Conversion.ordinary {st : FlagFileState} (c : Conversion st.bytes text)
    (mode : opts.forceRpath = true) (note : st.notes = some frame)
    (s : OriginalComparison.Source opts st.bytes text st.parsed.elf)
    (conv : (decide (((st.parsed.elf.dynamic.getD #[]).filter (·.isRpathish)).size > 1) ||
      ((st.parsed.elf.dynamic.getD #[]).filter (·.isRpathish)).any (fun row => row.tag != DynTag.rpath &&
        (st.parsed.elf.dynstr.bind (·.lookup row.value.toNat)).any fun old => text.size ≤ old.size))=true) :
    flagPathResult opts st text = .ok (.bytes (emit st.bytes s.words)) := by
  have noout : cacheFreePath? opts st.bytes text st.retained.isSome frame = none := by
    unfold cacheFreePath?; rw [mode,c.first]; rfl
  unfold flagPathResult
  simp only [note,noout,mode,conv,↓reduceIte]
  exact (OriginalComparison.fromOriginal s).1
end Patchelf.Elf.ResolutionCache.Phases
