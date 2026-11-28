import SectionAssignment
import CarrierEvaluation
import Editor.Window

namespace SectionAssignment
open Editor Editor.Header Editor.ResolutionNote Acquisition CarrierEvaluation ElfTheory

private def payloads (f : Area → ByteArray) (as : Carriers Area) : Carriers ByteArray :=
  (as.1.map f,as.2.map fun (a,qs) => (f a,qs.map (Option.map f)))

private theorem optionalPure (src : ByteArray) (a : Option Area) :
  eval src (a.mapM (pure (f := Reading))) = .ok a := by cases a <;> rfl

private theorem through {x : Except String α} {f : α → Except String β} {g : α → Except String γ}
    (step : ∀ v, f v = (g v).map h) : (x >>= f) = (x >>= g).map h := by
  cases x with
  | error e => rfl
  | ok v => exact step v

private theorem okMap {xs : List α} (f : α → β) :
    xs.mapM (fun i => (.ok (f i) : Except String β)) = .ok (xs.map f) := List.mapM_pure

theorem by_areas (src : ByteArray) :
    eval src (carriers src.size fetch) =
      (eval src (carriers src.size pure)).map (payloads (·.bytes src)) := by
  unfold carriers
  simp only [eval_bind, eval_fetch, eval_mapM, eval_pure, eval_optional, optionalPure, okMap]
  apply through; intro head
  apply through; intro ss
  apply through; intro ps
  simp [bind,Except.bind,Except.map,okMap,payloads,List.map_map,Function.comp_def]

private def spans (as : Carriers Area) := as.1 ++ as.2.flatMap fun (a,qs) => a :: qs.reduceOption

private theorem same_bytes {as : Carriers Area} {f g : Area → ByteArray}
    (keep : ∀ a ∈ spans as, f a = g a) : payloads f as = payloads g as := by
  rcases as with ⟨ss,ps⟩
  apply Prod.ext
  · exact List.map_congr_left fun a h => keep a (List.mem_append_left _ h)
  · apply List.map_congr_left
    rintro ⟨n,qs⟩ h
    have retained (a) (inside : a ∈ n :: qs.reduceOption) := keep a
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(n,qs),h,inside⟩))
    apply Prod.ext (retained n (.head _))
    apply List.map_congr_left
    intro a ha
    cases a with
    | none => rfl
    | some a => simpa using retained a (.tail _ (List.mem_filterMap.mpr ⟨some a,ha,rfl⟩))

private def tableSource (v : View) := (carriers v.size pure).run.run v
private def viewSite (v : View) : Except String Section.Site := do
  let t ← Section.rows v false
  let ns := (← Section.stringTable (v.read 0 64) t.2).file
  return ⟨t,ns,← Section.Scope.lookup (t.2,v.area ns) ".interp".toUTF8⟩

private def namedSite (v : View) := (viewSite v).toOption.map (·.entry.file)

private theorem fromSome {x : Except String α} (eq : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

/-- The immediate two readings and the optional later kernel reading of the
    fresh named section, conditional on a consumer binding that extent. -/
def Published (src out interp : ByteArray) (kernelNext : Bool) :=
  let notes := (carriers out.size fetch).run.run out = (carriers src.size fetch).run.run src
  Editor.Interpreter.named out = .ok interp ∧ if kernelNext then notes ∧
    ((Editor.Interpreter.site out).toOption.bind fun s => let raw := s.entry.file.bytes out
      if raw.size = s.entry.file.len then rebound raw else none) = some interp.data.toList else notes

abbrev Assignment.checked (p : Assignment src path interp) := Published src p.file interp false

/-- Qualify directory elections and source storage. The actual opaque value reader
    is never run on the proposed file. The path writer's installed wire theorem
    supplies a new pathname; the complete original slice supplies a shared one. -/
def certificate? (p : Assignment src path interp) (kernelNext := false) :
    Option (PLift (Published src p.file interp kernelNext)) := do
  let v := View.schedule src p.writes
  let ⟨rs,orig⟩ ← (tableSource src).toOption.attach
  let site := p.oldName.getD p.wire
  let held := spans rs ++ p.oldName.toList
  let raw := p.oldName.elim (interp.push 0) (·.bytes src)
  if h : (tableSource v).toOption = some rs ∧ namedSite v = some site ∧ held.all (·.stop ≤ src.size) ∧
      preserves src held p.writes ∧ p.wire.stop ≤ (emit src p.base.writes).size ∧
      preserves (emit src p.base.writes) [p.wire] p.edits ∧
      agrees kernelNext raw interp then
    return ⟨by
      obtain ⟨roots,selected,bounds,permitted,wireBound,wireKept,satisfied⟩ := h
      have oldT : tableSource src = .ok rs := fromSome orig
      have form := View.schedule_eq src p.writes
      change v = View.source p.file at form
      rw [form] at roots selected
      have keeps (a) (mem : a ∈ held) := OldStorage.emit_keeps src p.writes held a permitted mem
        (of_decide_eq_true (List.all_eq_true.mp bounds a mem))
      obtain ⟨s,hs,pos⟩ := Option.map_eq_some_iff.mp selected
      have found : Section.site p.file ".interp".toUTF8 = .ok s := fromSome hs
      have whole : raw.size = s.entry.file.len := by
        rw [pos]
        cases ho : p.oldName with
        | none => simp [site,raw,ho,Assignment.wire]
        | some a =>
          have mem : a ∈ held := List.mem_append_right _ (by simp [ho])
          have bounded : a.pos+a.len ≤ src.size := of_decide_eq_true (List.all_eq_true.mp bounds a mem)
          simp [site,raw,ho,Area.bytes,ByteArray.size_extract,Nat.min_eq_left bounded,Area.stop]
      have bytes : s.entry.file.bytes p.file = raw := by
        rw [pos]
        cases ho : p.oldName with
        | some a =>
          have mem : a ∈ held := List.mem_append_right _ (by simp [ho])
          simpa [site,raw,ho] using keeps a mem
        | none =>
          have kept := OldStorage.emit_keeps (emit src p.base.writes) p.edits [p.wire] p.wire wireKept (.head _) wireBound
          have installed := p.base.published.2.2.1
          change p.wire.bytes (emit src p.base.writes) = interp.push 0 at installed
          simpa [site,raw,ho,Assignment.file,Assignment.writes,emit,List.foldl_append] using kept.trans installed
      obtain ⟨_,named,next,rfl⟩ := (share_next_iff kernelNext raw interp).2 satisfied
      have notes : eval p.file (carriers p.file.size fetch) = eval src (carriers src.size fetch) := by
        rw [by_areas,by_areas]
        change (tableSource p.file).map _ = (tableSource src).map _
        rw [fromSome roots,oldT]
        exact congrArg Except.ok (same_bytes (fun a m => keeps a (List.mem_append_left _ m)))
      refine ⟨by simpa only [Editor.Interpreter.named,Editor.Interpreter.site,found,bind,Except.bind,pure,Except.pure,Except.ok.injEq,bytes] using named, ?_⟩
      cases kernelNext
      · exact notes
      · refine ⟨notes,?_⟩
        simpa only [Editor.Interpreter.site,found,Except.toOption,Option.bind_some,bytes,whole,↓reduceIte] using next rfl⟩
  else none

def derive? (src path interp : ByteArray) (room : Nat) (held : List Area := []) (kernelNext := false) :
    Option { out : ByteArray // Published src out interp kernelNext } := do
  let p ← assignment? src path interp room held kernelNext
  let ⟨proof⟩ ← certificate? p kernelNext
  return ⟨p.file,proof⟩

end SectionAssignment
