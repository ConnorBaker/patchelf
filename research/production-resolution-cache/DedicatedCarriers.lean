import DedicatedReads
import LoadRoster
import DedicatedDirectory

namespace DedicatedCarriers
open Editor.Header Editor.ResolutionNote Acquisition DedicatedReads
open private noteEntries originAt from Editor.ResolutionView

def roots (size : Nat) (ps : Array Entry) (p : Entry) :=
  pageSizes.map (originAt size ps p)

def held (size : Nat) (ps : Array Entry) (ss keep : List Entry) : List Area :=
  ss.map Entry.file ++ keep.flatMap fun p => p.file :: (roots size ps p).reduceOption

def payload (src : ByteArray) (size : Nat) (ps : Array Entry) (ss keep : List Entry) :
    Carriers ByteArray :=
  (ss.map (fun s => s.file.bytes src),keep.map fun p =>
    (p.file.bytes src,(roots size ps p).map (Option.map (·.bytes src))))

private theorem optional {c : Claims} (src : ByteArray) (o : Option Area)
    (read : ∀ a, o = some a → Reads c (fetch a) (a.bytes src)) :
    Reads c (o.mapM fetch) (o.map (·.bytes src)) := by
  cases o with
  | none => rfl
  | some a => exact (answer_bind _ (read a rfl)).trans rfl

/-- After the directory reads, each further query asks for an original
    surviving section, program or page area. -/
theorem from_rows {c : Claims} (src : ByteArray) (size : Nat) (head : ByteArray)
    (oldPs ss ps : Array Entry) (keepSs keepPs : List Entry)
    (header : Reads c (fetch ⟨0,64⟩) head)
    (secs : Reads c (noteEntries head size false) ss) (progs : Reads c (noteEntries head size true) ps)
    (srows : ss.toList.filter (·.kind == 7) = keepSs) (prows : ps.toList.filter (·.kind == 4) = keepPs)
    (loads : LoadRoster.loads ps = LoadRoster.loads oldPs)
    (keep : ∀ a ∈ held size oldPs keepSs keepPs, Reads c (fetch a) (a.bytes src)) :
    Reads c (carriers size fetch) (payload src size oldPs keepSs keepPs) := by
  unfold carriers
  apply Reads.bind header
  apply Reads.bind secs
  apply Reads.bind progs
  rw [srows,prows]
  apply Reads.bind (mapM keepSs (v := fun s => s.file.bytes src) (fun s hs => keep s.file (by
    simp only [held,List.mem_append,List.mem_map]; exact .inl ⟨s,hs,rfl⟩)))
  apply Reads.bind (mapM keepPs (v := fun p =>
    (p.file.bytes src,(roots size oldPs p).map (Option.map (·.bytes src)))) ?_)
  · exact Reads.pure _ _
  intro p hp
  unfold roots
  simp only [List.map_map]
  apply Reads.bind (mapM pageSizes (v := fun page => (originAt size oldPs p page).map (·.bytes src)) ?_)
  · exact Reads.bind (keep p.file (by simp only [held,List.mem_append,List.mem_flatMap,List.mem_cons]; exact .inr ⟨p,hp,.inl rfl⟩)) (Reads.pure _ _)
  intro page pageMem
  rw [LoadRoster.origin_eq loads]
  apply optional
  intro a origin
  apply keep
  simp only [held,List.mem_append,List.mem_flatMap,List.mem_cons]
  right
  refine ⟨p,hp,.inr ?_⟩
  simp only [roots,List.reduceOption,List.mem_filterMap,List.mem_map]
  exact ⟨some a,⟨page,pageMem,origin⟩,rfl⟩

/-- Retiring a nonzero-kind directory member only removes the member at that
    header identity; every other member keeps its order. -/
def survivors (rs : Array Entry) (tag base : Nat) :=
  rs.toList.filter fun r => r.kind == tag && r.base != base

theorem erased_filter (rs : Array Entry) (tag base : Nat) (positive : tag ≠ 0) :
    (DedicatedDirectory.erasedRows base rs).toList.filter (·.kind == tag) = survivors rs tag base := by
  obtain ⟨xs⟩ := rs
  simp only [DedicatedDirectory.erasedRows,Array.toList_map,survivors]
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    by_cases cut : r.base = base <;> by_cases hit : r.kind = tag <;>
      simp_all [DedicatedDirectory.blank,Ne.symm positive]

theorem untouched_filter (rs : Array Entry) (tag base : Nat) (positive : tag ≠ 0)
    (foreign : ∀ r ∈ rs.toList, r.base = base → r.kind ≠ tag) :
    (DedicatedDirectory.erasedRows base rs).toList.filter (·.kind == tag) = rs.toList.filter (·.kind == tag) := by
  rw [erased_filter rs tag base positive]
  apply List.filter_congr
  intro r hr
  by_cases cut : r.base = base <;> simp_all

theorem erased_loads (rs : Array Entry) (base : Nat)
    (foreign : ∀ r ∈ rs.toList, r.base = base → r.kind ≠ 1) :
    LoadRoster.loads (DedicatedDirectory.erasedRows base rs) = LoadRoster.loads rs := by
  apply Array.toList_inj.mp
  simpa only [LoadRoster.loads,Array.toList_filter] using untouched_filter rs 1 base (by decide) foreign

/-- Original row decode and one claimed table-buffer write certify the changed
    directory query without decoding the new buffer in a guard. -/
theorem blankEntries {c : Claims} (raw head : ByteArray) (size : Nat) (pg : Bool) (t : TableSpec)
    (spec : tableSpec head pg = .ok t) (width : raw.size = t.stride*t.count) (atRow : k < t.count)
    (before : table (DedicatedDirectory.view size t raw) head pg = .ok (area,rs))
    (write : Reads c (fetch ⟨t.pos,t.stride*t.count⟩) (DedicatedDirectory.amended raw t.stride k)) :
    Reads c (noteEntries head size pg) (DedicatedDirectory.erasedRows (t.pos+k*t.stride) rs) :=
  entries spec write (DedicatedDirectory.table_blank raw head size pg t spec width atRow before)

/-- Clearing these two non-LOAD directory rows asks for precisely the original
    surviving members' bytes. All unaffected ELF headers may differ in kind. -/
theorem from_blank {c : Claims} (src : ByteArray) (head : ByteArray) (ss ps : Array Entry) (s p : Nat)
    (header : Reads c (fetch ⟨0,64⟩) head)
    (secs : Reads c (noteEntries head src.size false) (DedicatedDirectory.erasedRows s ss))
    (progs : Reads c (noteEntries head src.size true) (DedicatedDirectory.erasedRows p ps))
    (foreign : ∀ r ∈ ps.toList, r.base = p → r.kind ≠ 1)
    (keep : ∀ a ∈ held src.size ps (survivors ss 7 s) (survivors ps 4 p), Reads c (fetch a) (a.bytes src)) :
    Reads c (carriers src.size fetch) (payload src src.size ps (survivors ss 7 s) (survivors ps 4 p)) :=
  from_rows src _ head ps _ _ _ _ header secs progs (erased_filter _ _ _ (by decide))
    (erased_filter _ _ _ (by decide)) (erased_loads ps p foreign) keep

end DedicatedCarriers
