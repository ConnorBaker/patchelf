import CachedPath
open Editor.ResolutionNote

namespace CacheContribution
/-- One changed occurrence in an ordered list. The other occurrences retain their exact values. -/
def once [BEq α] (step : Option α → α → Bool) (before after : List α) :=
  after.zipIdx.any fun (y,i) =>
    (step none y && after.eraseIdx i == before) ||
      before[i]?.any (fun x => step (some x) y && before.set i y == after)

abbrev Carrier := ByteArray × List (Option ByteArray)

def appendPacket (packet : ByteArray) (old : Option Carrier) (now : Carrier) :=
  let (prior,worlds) := old.getD (.empty,now.2.map (Option.map fun _ => ByteArray.empty))
  now == (prior ++ packet,worlds.map (Option.map (· ++ packet)))

def installs (before after : NoteState) (desc packet : ByteArray) : Bool := Id.run do
  let (some ⟨none,[]⟩,some (ss,ps)) := before | return false
  let (some ⟨some (some named),[mapped]⟩,some (ts,qs)) := after | return false
  return named == desc && mapped == desc &&
    once (fun orig bytes => orig.isNone && bytes == packet) ss ts &&
    once (appendPacket packet) ps qs

/-- Every answer of the existing carrier-specific request satisfies the value relation. -/
theorem of_requested (h : ElfTheory.CacheBuild.requested before desc packet i = some after) :
    installs before after desc packet := by
  unfold ElfTheory.CacheBuild.requested at h
  split at h <;> try contradiction
  next ss ps =>
    cases found : ps[i]? with
    | none => simp [found] at h
    | some x =>
      rcases x with ⟨bytes,worlds⟩
      simp [found] at h
      subst after
      simp [installs,once,List.any_eq_true]
      constructor
      · refine ⟨packet,ss.length,?_,?_⟩
        · simp [List.mk_mem_zipIdx_iff_getElem?]
        · simp [List.eraseIdx_eq_take_drop_succ]
      · let entry : Carrier := (bytes++packet,worlds.map (Option.map (·++packet)))
        refine ⟨entry.1,entry.2,i,?_,Or.inr ?_⟩
        · apply List.mk_mem_zipIdx_iff_getElem?.mpr
          simp [entry,(List.getElem?_eq_some_iff.mp found).1]
        · simp [found,appendPacket,entry]

theorem published (absent : inspect src = .ok ⟨none,[]⟩)
    (ok : ElfTheory.CacheBuild.publish src desc = .ok out) :
    installs (state src) (state out) desc (encode (Editor.Header.format src) desc) := by
  obtain ⟨_,h⟩ := ElfTheory.CacheBuild.publish_first absent ok
  exact of_requested h.symm

/-- Prepending is readable in both roles and retains the complete foreign packet. -/
example (f : Editor.Header.Format) :
    let desc : ByteArray := ⟨#[97,0,0]⟩
    let other := f.encode 4 4 ++ f.encode 4 4 ++ f.encode 3 4 ++ ⟨#[71,78,85,0,1,2,3,4]⟩
    let pkt := encode f desc
    let raw := pkt ++ other
    let carrier (b : ByteArray) : Carrier := (b,[some b])
    scan f pkt 4 true = ([desc],pkt.size) ∧ scan f raw 4 = ([desc],raw.size) ∧
      raw.extract pkt.size raw.size = other ∧
      installs (some ⟨none,[]⟩,some ([other],[carrier other]))
        (some ⟨some (some desc),[desc]⟩,some ([other,pkt],[carrier raw])) desc pkt = false := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide +kernel

end CacheContribution

/-- Check one actual publication against the supplied resolver descriptor, then
    compare identical section bytes at a second backing and two independent alterations. -/
def checkContribution (dir : System.FilePath) : IO Unit := do
  let read := fun (path : String) => IO.FS.readBinFile (dir / path)
  let src ← read "original.so"
  let out ← read "edited.so"
  let split ← read "split.so"
  let descriptor ← read "requested.bin"
  let old := state src
  let built := state out
  let accepts := fun s => CacheContribution.installs old s descriptor (encode (Editor.Header.format src) descriptor)
  let some (originalSections,_) := old.2 | throw (IO.userError "original note reading failed")
  let some (_,builtSegments) := built.2 | throw (IO.userError "published note reading failed")
  let residual : NoteState := (some ⟨none,[]⟩,some (originalSections,builtSegments))
  let damaged := state (← read "foreign.so")
  unless accepts built && state split == built && state (← read "detached.so") == built &&
      CachedPath.withoutCache out == some old &&
      CachedPath.withoutCache split == some residual && residual != old &&
      damaged.1 == built.1 && !accepts damaged && state (← read "object.so") == built do
    throw (IO.userError "cache contribution, backing or independent subscriber disagrees")
  let ambiguous := state (← read "front.so")
  for erased in ["front-erased.so","back-erased.so"] do
    unless CacheContribution.installs (state (← read erased)) ambiguous descriptor (encode (Editor.Header.format src) descriptor) do
      throw (IO.userError "both erased note states should realize the same cached answer")
  IO.println s!"note contribution holds; split residual retains program payloads {builtSegments.map (ByteArray.size ·.1)}"

#eval (do
  if let some dir ← IO.getEnv "ELF_CONTRIBUTION" then checkContribution dir : IO Unit)
