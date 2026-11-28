import Editor.ResolutionNote
import ElfTheory.CacheBuild
import Mathlib.Data.Set.Function
import Batteries.Tactic.OpenPrivate

namespace RowLoadDomain
open Editor Editor.Header ElfTheory
open private Layer layer layers owns origin elected lookup from ElfTheory.LoadMapping

/-- An owned BSS subread has an owner and flags even when its file origin is absent. -/
def reading (ps : Array Entry) (q lo : Nat) := ((pageOwner ps q lo).map Entry.info, filePage? ps q lo)
def owned (ps : Array Entry) (q : Nat) : Set Nat := {va | (pageOwner ps q va).isSome}

def pushes (src new : Array Entry) (q : Nat) (fresh : Entry) :=
  layers q new == (layers q src).push (layer q fresh)
def beyond (src : Array Entry) (q : Nat) (fresh : Entry) :=
  (layers q src).all fun old => Layer.last old < Layer.first (layer q fresh)
def outside (q : Nat) (fresh : Entry) (va : Nat) := !owns q va (layer q fresh)

private theorem flags (ps : Array Entry) (q va : Nat) :
    (pageOwner ps q va).map Entry.info = ((layers q ps).findRev? (owns q va)).map Layer.flags := by
  rw [elected]; simp [Option.map_map,Function.comp_def,layer]

private theorem fixed (h : pushes a b q fresh) (atPoint : outside q fresh va) :
    reading a q va = reading b q va := by
  have ha : ¬ owns q va (layer q fresh) := by simpa [outside] using atPoint
  have same : (layers q b).findRev? (owns q va) = (layers q a).findRev? (owns q va) := by
    rw [show layers q b = _ from beq_iff_eq.mp h,Array.findRev?_push_of_neg ha]
  apply Prod.ext
  · rw [reading,reading,flags,flags,same]
  · funext hi
    change filePage? a q va hi = filePage? b q va hi
    rw [lookup,lookup,same]

/-- The supplied LOAD lies after all original rounded LOADs. Every subscriber outside its pages,
    including every originally owned address, retains permissions and all subrange file origins. -/
theorem retains (h : pushes a b q fresh) (separated : beyond a q fresh) (extra : Set Nat)
    (granted : ∀ va ∈ extra, outside q fresh va) :
    Set.EqOn (reading a q) (reading b q) (owned a q ∪ extra) := by
  apply Set.EqOn.union _ (fun va m => fixed h (granted va m))
  intro va original
  change (pageOwner a q va).isSome = true at original
  have existsOwner : ((layers q a).findRev? (owns q va)).isSome = true := by
    rw [elected,Option.isSome_map]; exact original
  obtain ⟨entry,found⟩ := Option.isSome_iff_exists.mp existsOwner
  rw [Array.findRev?_eq_find?_reverse] at found
  have mem : entry ∈ layers q a := by simpa using Array.mem_of_find?_eq_some found
  unfold beyond at separated
  have earlier := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp separated entry mem)
  have inside := Array.find?_some found
  apply fixed h
  simp only [outside,owns,Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq] at inside ⊢
  have below : va/q < Layer.first (layer q fresh) := by omega
  simp [Nat.not_le_of_gt below]

/-- The symbolic insertion needs only the old directory, the offered LOAD and the enrolled addresses. -/
theorem source {a : Array Entry} {q : Nat} {fresh : Entry} (kind : fresh.kind = 1) (size : 0 < fresh.extent)
    (place : beyond a q fresh) (extra : Set Nat) (grant : ∀ va ∈ extra, outside q fresh va) :
    Set.EqOn (reading a q) (reading (a.push fresh) q) (owned a q ∪ extra) := by
  apply retains _ place extra grant
  simp [pushes,layers,layer,kind,size]

/-- At an explicitly observed original absence, a fresh owner is observable for any flags or backing. -/
theorem violates (h : pushes a b q fresh) (absent : pageOwner a q va = none)
    (covered : outside q fresh va = false) : reading a q va ≠ reading b q va := by
  have hit : owns q va (layer q fresh) := by simpa [outside] using covered
  intro same
  have e := congrArg Prod.fst same
  change (pageOwner a q va).map Entry.info = (pageOwner b q va).map Entry.info at e
  rw [absent,flags,show layers q b = _ from beq_iff_eq.mp h,Array.findRev?_push_of_pos hit] at e
  contradiction

end RowLoadDomain

open Editor Editor.Header Editor.ResolutionNote ElfTheory RowLoadDomain

private def check (p : Bool) (msg : String) : IO Unit := unless p do throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [original,built] := args | throw (IO.userError "expected post-rename source and broader BUILD output")
  let src ← IO.FS.readBinFile original
  let out ← IO.FS.readBinFile built
  let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory src)
  let (_,after) ← IO.ofExcept (Section.rows out true)
  let some names ← IO.ofExcept (CacheBuild.names src) | throw (IO.userError "no original dynamic names")
  let desc ← IO.ofExcept (ResolutionSearch.resolve (m:=Id) (fun _ => true) (fun _ => false) names)
  let packet := encode (format src) desc
  let some support := Dynamic.memorySupport src ps ss | throw (IO.userError "unreadable original subscribers")
  let areas := fileReaders ps support.ranges ++ (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (ps.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
  let (pos,va,ws) ← IO.ofExcept (Dynamic.freshPlace src packet ps ss [⟨0,(format src).headerSize⟩,pt,st]
    support areas 4 none (some 4))
  let (_,offered) ← IO.ofExcept (Section.rows (emit src ws) true)
  let some fresh := offered.findRev? (·.kind == 1) | throw (IO.userError "missing new LOAD")
  let some last := ps.findRev? (·.kind == 1) | throw (IO.userError "missing original LOAD")
  check (pos == 0x90230 && va == pos && fresh.va == 0x90000 && fresh.file.len == 0x2b0 &&
    packet.size == 128 && src.size == 0x72001) "unexpected source offer"
  check (Header.preserves src areas ws && LoadMapping.agrees offered after && !LoadMapping.agrees ps after &&
    (ResolutionNote.publish src desc).toOption == some out) "the offer and ordinary output disagree"
  check ((fileReaders ps [⟨va,1⟩]).isEmpty && !Header.preserves src (⟨0x38,1⟩ :: areas) ws &&
    Header.preserves src (⟨0x200,1⟩ :: areas) ws) "original absence or raw header subscriber was lost"
  for q in pageSizes do
    check (compatible ps q && compatible after q && beyond ps q fresh && pushes ps offered q fresh && pushes ps after q fresh)
      "registered fresh LOAD does not have the required structure"
    check (pageOwner ps q va |>.isNone) "packet VA already had an owner"
    check (!outside q fresh va && filePage? after q va (va+1) == some (4,pos)) "explicit absence did not distinguish"
    check (outside q fresh 0xa0000 && (pageOwner after q 0xa0000).isNone) "unaffected absence was lost"
    check ((pageOwner after q 0x50008).map Entry.info == some 6 && (filePage? after q 0x50008 0x50009).isNone)
      "original RW zero-fill changed"
    check (filePage? ps q 0x38 0x39 == some (5,0x38) && filePage? after q 0x38 0x39 == some (5,0x38) &&
      src[0x38]? == some 8 && out[0x38]? == some 10) "header-byte subscriber failed to distinguish"
    let lastStop := ((last.va+last.extent-1)/q+1)*q
    let some (_,back) := filePage? ps q (lastStop-1) lastStop | throw (IO.userError "old final page has no file origin")
    let tail := out.extract src.size (back+1)
    check (tail.size == back+1-src.size && tail.data.all (· == 0)) "former EOF zero bytes changed"
    IO.println s!"{q}-byte pages retain all originally owned lookups, last file end {back+1}, {tail.size} EOF zero bytes retained"
