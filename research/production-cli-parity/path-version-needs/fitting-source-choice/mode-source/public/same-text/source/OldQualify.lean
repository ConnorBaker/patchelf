import OldSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OriginalComparison
private def someAt (label : String) (x : Option α) : Except String {a // x = some a} :=
  match x with
  | none => .error label
  | some a => .ok ⟨a,rfl⟩
private def okAt (label : String) (x : Except ε α) : Except String {a // x = .ok a} :=
  match x with
  | .error _ => .error label
  | .ok a => .ok ⟨a,rfl⟩

def qualify (opts : Options) (src text : ByteArray) (e : ElfFile) :
    Except String (Source opts src text e) := do
  let ⟨(),poolOK⟩ ← okAt "requirePathPool" (requirePathPool src e)
  if hdefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false then
    let ⟨rows,hat⟩ ← someAt "DYNAMIC" e.dynamic
    let ⟨pool,hpo⟩ ← someAt "STRTAB" e.dynstr
    let ⟨i,hi⟩ ← someAt "path" ((finalTagIndex rows .runpath).orElse fun _ => finalTagIndex rows .rpath)
    let ⟨row,hr⟩ ← someAt "row" rows[i]?
    let ⟨old,ho⟩ ← someAt "previous" (pool.lookup row.value.toNat)
    let ⟨d,hd⟩ ← someAt "dynamic section" (e.dynamicIdx.bind (e.sections[·]?))
    let ⟨pi,hpi⟩ ← someAt "strtab index" e.dynstrIdx
    let ⟨st,hst⟩ ← someAt "strtab section" e.sections[pi]?
    have hs : e.dynstrIdx.bind (e.sections[·]?) = some st := by simp [hpi,hst]
    if diff : (old == text && (row.tag == (if opts.forceRpath then DynTag.rpath else .runpath) || e.verneedIdx.isNone)) = false then
      let ⟨v,hv⟩ ← okAt "adapter" (Adapter.ofElfFile e)
      let ⟨was,wasAt⟩ ← someAt "original spelling" (v.dynstr.toTable.lookup row.value.toNat)
      match hsel : exclusiveSlotAt? src e v row none (some text) with
      | some ((lo,hi'),some slot) =>
        if fit : text.size ≤ hi'-lo then
          let ⟨(words,reads),sched⟩ ← StoredNeeded.marked (oldPlan src ⟨st.offset.val,st.encodedSize⟩ slot
            ((if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat))
          if license : StoredNeeded.Licensed src words reads then
            return ⟨v,rows,pool,row,i,lo,hi',old,d,st,slot,words,reads,poolOK,hdefs,hat,hpo,hi,hr,ho,
              hd,hs,diff,hv,hsel,fit,pi,was,hpi,hst,wasAt,sched,license⟩
          throw "joint writes conflict with original reads"
        throw "insufficient fitting range"
      | _ => throw "no selected mode assignments"
    throw "nominal row takes early return"
  throw "VERDEF outside ordinary profile"
end OriginalComparison
