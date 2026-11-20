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

private def kept (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) (name : ByteArray)
    (seen : (StringTable.mk (pool.bytes src)).lookup i = some name) :
    Except String (PLift ((StringTable.mk (pool.bytes (emit src ws))).lookup i = some name)) := do
  let area := Span.mk (pool.pos+i) (name.size+1)
  let ⟨frame⟩ ← Soname.demand (Licensed src ws [area]) "overwritten section version name"
  let ⟨fits⟩ ← Soname.demand (pool.pos+pool.len ≤ src.size) "invalid section version pool"
  have length : (pool.bytes src).size = pool.len := by
    simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fits]
  have limit : i+name.size < pool.len := by simpa only [length] using (VerdefPath.lookup_support seen).1
  have outFit : pool.pos+pool.len ≤ (emit src ws).size := by simpa only [emit_size] using fits
  have outLength : (pool.bytes (emit src ws)).size = pool.len := by
    simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fits]
  return ⟨VerdefPath.lookup_replay seen (outLength ▸ limit) (fun j lo hi => by
    rw [VerdefPath.pool_byte pool outFit j (by omega),VerdefPath.pool_byte pool fits j (by omega)]
    have within : area.pos+area.len ≤ src.size := (frame.2 area (by simp)).1
    have outWithin : area.pos+area.len ≤ (emit src ws).size := by simpa only [emit_size] using within
    have h := congrArg (fun b : ByteArray => b[j-i]?) (emit_read frame (by simp : area ∈ [area]))
    dsimp only at h
    rw [VerdefPath.pool_byte area outWithin _ (by dsimp [area]; omega),
        VerdefPath.pool_byte area within _ (by dsimp [area]; omega)] at h
    simpa only [show area.pos + (j-i) = pool.pos+j by dsimp [area]; omega] using h)⟩

private def licensedWord (v : View) (src : ByteArray) (ws : Words) (pool extent w : Span) :
    Except String (PLift (wordDemand v.format extent ⟨pool.bytes (emit src ws)⟩ (emit src ws) w =
      wordDemand v.format extent ⟨pool.bytes src⟩ src w)) := do
  let oldTable := StringTable.mk (pool.bytes src)
  let newTable := StringTable.mk (pool.bytes (emit src ws))
  let ⟨hword⟩ ← Soname.demand (Licensed src ws [w]) "overwritten section provider index"
  let ⟨provider,read⟩ ← stored (oldTable.lookup (v.format.read src w.pos w.len))
  let ⟨same⟩ ← kept src ws pool _ provider read
  let ⟨(value,trace),old⟩ ← marked ((requirementAt v.format extent ⟨true,w,oldTable,oldTable⟩).run src)
  let ⟨lic⟩ ← Soname.demand (Licensed src ws trace) "overwritten section version record"
  let ⟨names⟩ ← allFacts (fun s => do
    let i := v.format.read (s.bytes src) 8 4
    let ⟨name,seen⟩ ← stored (oldTable.lookup i)
    let ⟨keep⟩ ← kept src ws pool i name seen
    return (PLift.up (fun n hn => by
      obtain rfl := Option.some.inj (seen.symm.trans hn)
      exact keep) : PLift (Name src v.format oldTable newTable s))) (trace.drop 2)
  have planned := qrequirement oldTable newTable old names
  have lifted := (requirementAt v.format extent ⟨true,w,newTable,newTable⟩).replay planned (fun _ hs => emit_read lic hs)
  have code := VersionSupport.scalar hword v.format
  return ⟨by
    unfold wordDemand
    rw [code]
    dsimp only [newTable,oldTable] at same read lifted old ⊢
    simp only [same,read,lifted,old,bind,Except.bind]⟩

private def sectionsForWords (src : ByteArray) (v : View) (ws : Words) :
    Except String (PLift (PathVersionNeeds.sections (emit src ws) v = PathVersionNeeds.sections src v)) := do
  let ⟨all⟩ ← allFacts (fun (p : ClassView.Section × Nat) => (do
    if h : p.1.kind = 0x6ffffffe then
      let f := v.format
      let ⟨info⟩ ← Soname.demand (Licensed src ws [f.sectionTable.locate .info (v.shBase p.2)]) "changed version count"
      let ⟨pool,linked⟩ ← stored (v.sections[p.1.link]?)
      let ⟨(words,trace),read⟩ ← marked ((versions f p.1.file p.1.file.pos (f.field src f.sectionTable (v.shBase p.2) .info)).run src)
      let ⟨lic⟩ ← Soname.demand (Licensed src ws trace) "changed linked version directory"
      let ⟨names⟩ ← allFacts (fun w => licensedWord v src ws pool.file p.1.file w) words
      return ⟨fun _ => ⟨info,fun p' other => by
        obtain rfl := Option.some.inj (other.symm.trans linked)
        exact ⟨words,trace,read,lic,names⟩⟩⟩
    else return ⟨fun hdr => False.elim (h hdr)⟩ : Except String (PLift (p.1.kind = 0x6ffffffe → NeedsEntry v src ws p.1 p.2)))) v.sections.zipIdx.toList
  return ⟨sectionReads v src ws (fun p hp => all p (Array.mem_toList_iff.mpr hp))⟩

def sectionsForRange (src req : ByteArray) (v : View) (area : Span) (ix len : Nat) :=
  sectionsForWords src v (rangeWords src req area ix len)

def sectionsForPlan (src _req : ByteArray) (v : View) (ws : Words) (_area : Span) (_ix _len : Nat) :=
  sectionsForWords src v ws

end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.sectionsForPlan
