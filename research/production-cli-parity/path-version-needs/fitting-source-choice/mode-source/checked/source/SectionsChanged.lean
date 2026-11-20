import LinkedSlot
import Certify
import RoleEvidence
open Patchelf.Elf ClassView StoredNeeded VersionSupport.PoolRecords Patchelf.Research
namespace VersionSupport.Fitting
set_option maxHeartbeats 700000
structure NeedsEntry (v : View) (src : ByteArray) (ws : Words) (sec : ClassView.Section) (i : Nat) : Prop where
  count : physical src ws (v.format.sectionTable.locate .info (v.shBase i))
  resources : ∀ (pool : ClassView.Section), v.sections[sec.link]? = some pool →
    ∃ words trace,
      (versions v.format sec.file sec.file.pos (v.format.field src v.format.sectionTable (v.shBase i) .info)).run src = .ok (words,trace) ∧
      Licensed src ws trace ∧ ∀ w ∈ words, wordDemand v.format sec.file ⟨pool.file.bytes (emit src ws)⟩ (emit src ws) w = wordDemand v.format sec.file ⟨pool.file.bytes src⟩ src w

private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl

private theorem filterEq {f g : α → Except String (Option β)} (xs : List α) (eq : ∀ a ∈ xs, f a = g a) :
    xs.filterMapM f = xs.filterMapM g := by
  have restricted : (fun x : {a // a ∈ xs} => f x.val) = (fun x => g x.val) := funext fun x => eq x.val x.property
  simpa using congrArg xs.attach.filterMapM restricted

theorem sectionReads (v : View) (src : ByteArray) (ws : Words)
    (qualified : ∀ p ∈ v.sections.zipIdx, p.1.kind = 0x6ffffffe → NeedsEntry v src ws p.1 p.2) :
    PathVersionNeeds.sections (emit src ws) v = PathVersionNeeds.sections src v := by
  simp only [PathVersionNeeds.sections,PathVersionNeeds.sectionsWith,Array.toList_filterMapM]
  apply filterEq
  intro p hp
  obtain ⟨sec,i⟩ := p
  by_cases kind : sec.kind = 0x6ffffffe
  · obtain ⟨count,res⟩ := qualified (sec,i) (Array.mem_toList_iff.mp hp) kind
    simp only [bne_iff_ne,kind,ne_eq,not_true_eq_false,if_false]
    cases find : v.sections[sec.link]? with
    | none => rfl
    | some pool =>
      obtain ⟨words,trace,read,traceOK,wordOK⟩ := res pool find
      have counter := scalar count v.format
      change v.format.field (emit src ws) _ _ _ = v.format.field src _ _ _ at counter
      simp only [emit_size,counter,read,
        (versions _ _ _ _).replay read (fun _ hs => emit_read traceOK hs)]
      have mapped := mappedEq words (fun w hw => wordOK w hw)
      unfold wordDemand at mapped
      simp only [okBind] 
      dsimp only at mapped
      exact congrArg (fun (m : Except String (List PathVersionNeeds.Demand)) => do
        pure PUnit.unit
        need (sec.file.within src.size && pool.kind == 3 && pool.file.within src.size) "invalid section VERNEED extent or pool"
        need (v.format.field src v.format.sectionTable (v.shBase i) .info ≤ sec.file.len/16) "section VERNEED count exceeds extent"
        let names ← m
        pure (some names)) mapped
  · simp [kind]

private def kept (b req : ByteArray) (lo hi i : Nat) (n : ByteArray)
    (read : (StringTable.mk b).lookup i = some n)
    (ordered : lo ≤ hi) (bound : hi < b.size) (fit : req.size ≤ hi-lo) :
    Except String (PLift ((StringTable.mk (rewritePathRange b lo hi req)).lookup i = some n)) := do
  let ⟨same⟩ ← Soname.demand (FreshPath.NameAgreement b req lo hi i n) "overwritten section version name"
  return ⟨FreshPath.rewrite_keeps_name read ordered bound fit same⟩

def changedWordFor (v : View) (src req : ByteArray) (ws : Words) (area extent w : Span) (ix len : Nat)
    (bounds : area.pos+area.len ≤ src.size ∧ ix+len < area.len ∧ req.size ≤ len)
    (patch : area.bytes (emit src ws) = rewritePathRange (area.bytes src) ix (ix+len) req) :
    Except String (PLift (wordDemand v.format extent ⟨area.bytes (emit src ws)⟩ (emit src ws) w =
      wordDemand v.format extent ⟨area.bytes src⟩ src w)) := do
  let original := area.bytes src
  let oldTable := StringTable.mk original
  let newTable := StringTable.mk (rewritePathRange original ix (ix+len) req)
  have size : ix+len < original.size := by simpa [original,Span.bytes,Nat.min_eq_left bounds.1] using bounds.2.1
  let ⟨hword⟩ ← Soname.demand (Licensed src ws [w]) "overwritten section provider index"
  let ⟨provider,read⟩ ← stored (oldTable.lookup (v.format.read src w.pos w.len))
  let ⟨same⟩ ← kept original req ix (ix+len) _ provider read (by omega) size (by have := bounds.2.2; omega)
  let ⟨(value,trace),old⟩ ← marked ((requirementAt v.format extent ⟨true,w,oldTable,oldTable⟩).run src)
  let ⟨lic⟩ ← Soname.demand (Licensed src ws trace) "overwritten section version record"
  let ⟨names⟩ ← allFacts (fun s => do
    let i := v.format.read (s.bytes src) 8 4
    let ⟨name,seen⟩ ← stored (oldTable.lookup i)
    let ⟨keep⟩ ← kept original req ix (ix+len) i name seen (by omega) size (by have := bounds.2.2; omega)
    return (PLift.up (fun n hn => by
      obtain rfl := Option.some.inj (seen.symm.trans hn)
      exact keep) : PLift (Name src v.format oldTable newTable s))) (trace.drop 2)
  have planned := qrequirement oldTable newTable old names
  have lifted := (requirementAt v.format extent ⟨true,w,newTable,newTable⟩).replay planned (fun _ hs => emit_read lic hs)
  have providerCode := VersionSupport.scalar hword v.format
  return ⟨by
    change area.bytes (emit src ws) = newTable.bytes at patch
    unfold wordDemand
    rw [patch,providerCode]
    dsimp only [newTable,oldTable,original] at same read lifted old ⊢
    simp only [same,read,lifted,old,bind,Except.bind]⟩

def changedWord (v : View) (src req : ByteArray) (area extent w : Span) (ix len : Nat)
    (bounds : area.pos+area.len ≤ src.size ∧ ix+len < area.len ∧ req.size ≤ len) :=
  changedWordFor v src req (rangeWords src req area ix len) area extent w ix len bounds
    (PathRange.emit_pool src req area ix len bounds.1 bounds.2.1)

private def sectionsForWords (src req : ByteArray) (v : View) (ws : Words) (area : Span) (ix len : Nat)
    (bounds : area.pos+area.len ≤ src.size ∧ ix+len < area.len ∧ req.size ≤ len)
    (patch : area.bytes (emit src ws) = rewritePathRange (area.bytes src) ix (ix+len) req) :
    Except String (PLift (PathVersionNeeds.sections (emit src ws) v = PathVersionNeeds.sections src v)) := do
  let ⟨all⟩ ← allFacts (fun (p : ClassView.Section × Nat) => (do
    if h : p.1.kind = 0x6ffffffe then
      let f := v.format
      let ⟨info⟩ ← Soname.demand (Licensed src ws [f.sectionTable.locate .info (v.shBase p.2)]) "changed version count"
      let ⟨pool,linked⟩ ← stored (v.sections[p.1.link]?)
      let ⟨areaEq⟩ ← Soname.demand (pool.file.pos = area.pos ∧ pool.file.len = area.len) "another linked version pool"
      have matchArea : pool.file = area := by cases h : pool.file; cases area; simp_all
      let ⟨(words,trace),read⟩ ← marked ((versions f p.1.file p.1.file.pos (f.field src f.sectionTable (v.shBase p.2) .info)).run src)
      let ⟨lic⟩ ← Soname.demand (Licensed src ws trace) "changed linked version directory"
      let ⟨names⟩ ← allFacts (fun w => changedWordFor v src req ws area p.1.file w ix len bounds patch) words
      return ⟨fun _ => ⟨info,fun p' other => by
        obtain rfl := Option.some.inj (other.symm.trans linked)
        exact ⟨words,trace,read,lic,by simpa only [matchArea] using names⟩⟩⟩
    else return ⟨fun hdr => False.elim (h hdr)⟩ : Except String (PLift (p.1.kind = 0x6ffffffe → NeedsEntry v src ws p.1 p.2)))) v.sections.zipIdx.toList
  return ⟨sectionReads v src ws (fun p hp => all p (Array.mem_toList_iff.mpr hp))⟩

private def slotBounds (src req : ByteArray) (area : Span) (ix len : Nat) :=
  Soname.demand (area.pos+area.len ≤ src.size ∧ ix+len < area.len ∧ req.size ≤ len) "path slot outside source"

def sectionsForRange (src req : ByteArray) (v : View) (area : Span) (ix len : Nat) := do
  let ⟨bounds⟩ ← slotBounds src req area ix len
  sectionsForWords src req v (rangeWords src req area ix len) area ix len bounds
    (PathRange.emit_pool src req area ix len bounds.1 bounds.2.1)

def sectionsForPlan (src req : ByteArray) (v : View) (ws : Words) (area : Span) (ix len : Nat) := do
  let ⟨bounds⟩ ← slotBounds src req area ix len
  let ⟨projected,seen⟩ ← RuntimePathStop.originalSpan src ws area
  let ⟨patch⟩ ← Soname.demand (projected = rewritePathRange (area.bytes src) ix (ix+len) req)
    "planned assignments change other version pool bytes"
  sectionsForWords src req v ws area ix len bounds (seen.trans patch)

end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.changedWord
