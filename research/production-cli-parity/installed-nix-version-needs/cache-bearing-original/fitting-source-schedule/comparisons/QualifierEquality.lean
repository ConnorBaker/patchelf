import OldQualify
import SelectedSchedule
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace SlotComparison
open OriginalComparison
private def someAt (label : String) (x : Option α) : Except String {a // x = some a} :=
  match x with
  | none => .error label
  | some a => .ok ⟨a,rfl⟩
private def okAt (label : String) (x : Except ε α) : Except String {a // x = .ok a} :=
  match x with
  | .error _ => .error label
  | .ok a => .ok ⟨a,rfl⟩


private def previousMarked (original current : Except String α) (agree : current = original) :
    Except String {x // current = .ok x} := do
  let ⟨val,found⟩ ← StoredNeeded.marked original
  return ⟨val,agree.trans found⟩

private theorem previousMarked_eq (original current : Except String α) (agree : current = original) :
    previousMarked original current agree = StoredNeeded.marked current := by
  subst current
  cases original <;> rfl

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
    if diff : (old == text) = false then
      let ⟨v,hv⟩ ← okAt "adapter" (Adapter.ofElfFile e)
      let ⟨was,wasAt⟩ ← someAt "original spelling" (v.dynstr.toTable.lookup row.value.toNat)
      match hsel : exclusiveSlotAt? src e v row none (some text) with
      | some ((lo,hi'),some slot) =>
        if fit : text.size ≤ hi'-lo then
          let mode := (if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat
          let ⟨(words,reads),sched⟩ ← previousMarked (oldPlan src ⟨st.offset.val,st.encodedSize⟩ slot mode) (slot.schedule mode)
            (selected_schedule src text e v row st was pi hpi hst wasAt hsel)
          if license : StoredNeeded.Licensed src words reads then
            return ⟨v,rows,pool,row,i,lo,hi',old,d,st,slot,words,reads,poolOK,hdefs,hat,hpo,hi,hr,ho,
              hd,hs,diff,hv,hsel,fit,pi,was,hpi,hst,wasAt,sched,license⟩
          throw "joint writes conflict with original reads"
        throw "insufficient fitting range"
      | _ => throw "no selected mode assignments"
    throw "unchanged spelling"
  throw "VERDEF outside ordinary profile"
theorem qualify_eq (opts : Options) (src text : ByteArray) (e : ElfFile) :
    qualify opts src text e = OriginalComparison.qualify opts src text e := by
  unfold qualify OriginalComparison.qualify
  simp only [previousMarked_eq]
  rfl
end SlotComparison
#print axioms SlotComparison.qualify_eq
