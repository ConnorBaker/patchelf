import PlainForce
import CacheModePlan
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
open ResolutionCache.Phases CacheFitImage.TwoMode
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

def original (src text : ByteArray) : Option ((out : ByteArray) × PLift (∃ mid frame clean,
    ∀ dbg, flagPathResult (options "edited" dbg true) (cachedState clean mid frame) text = .ok (.bytes out) ∧
      ∃ (pe : ParsedElf) (a : Ready (FileTrailer.split src pe.elf).body pe.elf), parse src = .ok pe ∧
       clean = StoredNeeded.emit (FileTrailer.split src pe.elf).body a.x.val ∧ parse clean = .ok mid ∧
       frame = NoteFrame.common (ResolutionCache.Projection.kept a.after))) := do
  let pe ← observed (parse src)
  let body := (FileTrailer.split src pe.val.elf).body
  let a ← sourceReady body pe.val.elf
  let mid ← typedReadSource body a.x.val a.valid a.enough pe.val.elf pe.val.isValid a.n
  let clean := StoredNeeded.emit body a.x.val
  let p ← acquire clean text mid.val.elf
  let c ← conversion clean text
  let rows := (mid.val.elf.dynamic.getD #[]).filter (·.isRpathish)
  if h : (decide (rows.size > 1) || rows.any fun r => r.tag != .rpath &&
      (mid.val.elf.dynstr.bind (·.lookup r.value.toNat)).any fun old => text.size ≤ old.size) = true then
    let frame := NoteFrame.common (ResolutionCache.Projection.kept a.after)
    return ⟨p.output (options "edited" false true),⟨mid.val,frame,clean,fun dbg =>
      ⟨p.forced (opts:=options "edited" dbg true) (st:=cachedState clean mid.val frame) c rfl rfl h,pe.val,a,pe.property,rfl,mid.property,rfl⟩⟩⟩
  none
end PlainForce
#print axioms PlainForce.original
