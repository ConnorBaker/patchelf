import DedicatedCarriers
import DedicatedViews
import ElfTheory.Addition

namespace OldNote
open Editor Editor.Header Editor.ResolutionNote Acquisition ElfTheory
open ResidualFile DedicatedReads
local instance : DecidableEq NoteState := fun a b => inferInstanceAs (Decidable (a = b))
open private noteEntries from Editor.ResolutionView

private def choose {α : Type} (r : Option (Except String α)) : Option {a // r = some (.ok a)} :=
  match r with | some (.ok a) => some ⟨a,rfl⟩ | _ => none
private def okay {α : Type} (r : Except String α) : Option {a // r = .ok a} :=
  match r with | .ok a => some ⟨a,rfl⟩ | _ => none

private def known (c : Claims) (src : ByteArray) (a : Area) : Bool :=
  ((answer c (fetch a).run).bind Except.toOption) == some (a.bytes src)
private theorem fetch_known (seen : known c src a) : Reads c (fetch a) (a.bytes src) := by
  unfold known at seen
  unfold Reads
  cases h : answer c (fetch a).run with
  | none => simp [h] at seen
  | some r => cases r with
    | ok x => simpa [h,Except.toOption] using seen
    | error _ => simp [h,Except.toOption] at seen

/-- Classify effective runtime packets at the prescribed page origins using only original payload bytes. -/
private def silent (c : Claims) (src : ByteArray) (f : Format) (ps : Array Entry) (p : Entry) : Bool :=
  DedicatedViews.skipped ps p || (noteOrigins src.size ps p).toOption.any fun xs =>
    !xs.isEmpty && xs.all fun a => known c src a && (scan f (a.bytes src) p.alignment).1.isEmpty

private theorem clean (seen : silent c src f ps p) :
    DedicatedViews.Clean c src src.size f ps p := by
  rcases Bool.or_eq_true_iff.mp seen with h | h
  · exact .inl h
  · cases e : noteOrigins src.size ps p with
    | error _ => simp [e,Except.toOption] at h
    | ok as =>
      simp [e,Except.toOption,List.all_eq_true] at h
      exact .inr ⟨as,e,h.1,fun a m => ⟨fetch_known (h.2 a m).1,(h.2 a m).2⟩⟩

private abbrev packet (src : ByteArray) (ps ss : Array Entry) :=
  DedicatedCarriers.payload src src.size ps (ss.toList.filter (·.kind == 7)) (ps.toList.filter (·.kind == 4))

private def interpret (src : ByteArray) (c : Claims) :
    Option (PLift (answer c (noteState src.size) = some (state src))) := do
  let head := (Area.mk 0 64).bytes src
  let ⟨ss,sections⟩ ← choose (answer c (noteEntries head src.size false).run)
  let ⟨ps,programs⟩ ← choose (answer c (noteEntries head src.size true).run)
  let ⟨labels,strings⟩ ← okay (Section.stringTable head ss)
  let ⟨(),good⟩ ← okay (check head)
  let ⟨none,names⟩ ← okay (Section.Scope.lookup? (ss,labels.file.bytes src) sectionName) | none
  let held := DedicatedCarriers.held src.size ps (ss.toList.filter (·.kind == 7)) (ps.toList.filter (·.kind == 4))
  if h : known c src ⟨0,64⟩ ∧ known c src labels.file ∧ (∀ p ∈ ps.toList, silent c src (format head) ps p) ∧
      (∀ a ∈ held, known c src a) ∧ state src = (some ⟨none,[]⟩,some (packet src ps ss)) then
    have v := DedicatedViews.absent (fetch_known h.1) good sections programs strings (fetch_known h.2.1) names
      (fun p m => clean (h.2.2.1 p m))
    have k := DedicatedCarriers.from_rows src src.size head ps ss ps _ _ (fetch_known h.1)
      sections programs rfl rfl rfl (fun a m => fetch_known (h.2.2.2.1 a m))
    return ⟨(answer_bind _ v).trans ((answer_bind _ k).trans (by rw [h.2.2.2.2]; rfl))⟩
  else none

/-- Only the two original directory windows take prescribed bytes. Every payload comes from the source. -/
def geometry (src : ByteArray) (ws : Writes) :
    Option (PLift (state (View.schedule src ws) = state src)) := do
  let head := (Area.mk 0 64).bytes src
  let dirs ← [true,false].mapM fun pg => do
    let t ← (tableSpec head pg).toOption
    return Area.mk t.pos (t.stride*t.count)
  let held := ((noteState src.size).spans src).filter (!dirs.contains ·)
  let projected := View.schedule src ws
  let claims := dirs.map (fun a => (a,projected.area a)) ++ held.map (fun a => (a,a.bytes src))
  let ⟨known⟩ ← interpret src claims
  if h : projected.size = src.size ∧ (∀ a ∈ held, a.stop ≤ src.size) ∧ preserves src held ws then
    have bound : ∀ h ∈ claims, h.1.bytes (emit src ws) = h.2 := by
      intro r hr
      simp only [claims,List.mem_append,List.mem_map] at hr
      rcases hr with ⟨a,_,rfl⟩ | ⟨a,mem,rfl⟩
      · simp [projected,View.schedule_eq]
      · exact OldStorage.emit_keeps src ws _ _ h.2.2 mem (h.2.1 a mem)
    have result := answer_sound _ _ _ bound known
    return ⟨by change (noteState projected.size).run projected = state src; rw [h.1]; simpa only [projected,View.schedule_eq] using result⟩
  else none

end OldNote
