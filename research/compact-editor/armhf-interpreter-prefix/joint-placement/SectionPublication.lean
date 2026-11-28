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

private theorem drop_zero (b : ByteArray) : Interpreter.counted (b.push 0) = b := by
  apply ByteArray.ext
  simp [Interpreter.counted,ByteArray.data_extract,ByteArray.data_push,← ByteArray.size_data]


abbrev Assignment.checked (p : Assignment src path interp) :=
  Editor.Interpreter.named p.file = .ok interp ∧
    (carriers p.file.size fetch).run.run p.file = (carriers src.size fetch).run.run src

/-- Qualify directory elections and source storage. The actual opaque value reader
    is never run on the proposed file. The path writer's installed wire theorem
    supplies a new pathname; the complete original slice supplies a shared one. -/
def certificate? (p : Assignment src path interp) : Option (PLift p.checked) := do
  let v := View.schedule src p.writes
  let ⟨rs,orig⟩ ← (tableSource src).toOption.attach
  let site := p.oldName.getD p.wire
  let held := spans rs ++ p.oldName.toList
  if h : (tableSource v).toOption = some rs ∧ namedSite v = some site ∧ held.all (·.stop ≤ src.size) ∧
      preserves src held p.writes ∧ p.wire.stop ≤ (emit src p.base.writes).size ∧
      preserves (emit src p.base.writes) [p.wire] p.edits ∧
      (p.oldName.map fun a => Interpreter.counted (a.bytes src)) = p.oldName.map (fun _ => interp) then
    return ⟨by
      obtain ⟨roots,selected,bounds,permitted,wireBound,wireKept,oldCount⟩ := h
      have oldT : tableSource src = .ok rs := fromSome orig
      have form := View.schedule_eq src p.writes
      change v = View.source p.file at form
      rw [form] at roots selected
      have keeps (a) (mem : a ∈ held) := OldStorage.emit_keeps src p.writes held a permitted mem
        (of_decide_eq_true (List.all_eq_true.mp bounds a mem))
      constructor
      · obtain ⟨s,hs,pos⟩ := Option.map_eq_some_iff.mp selected
        have found : Section.site p.file ".interp".toUTF8 = .ok s := fromSome hs
        simp only [Interpreter.named,Interpreter.site,found,bind,Except.bind,pure,Except.pure,Except.ok.injEq,pos]
        cases ho : p.oldName with
        | some a =>
          have mem : a ∈ held := List.mem_append_right _ (by simp [ho])
          simpa [site,ho,keeps a mem] using (show Interpreter.counted (a.bytes src) = interp by simpa [ho] using oldCount)
        | none =>
          have kept := OldStorage.emit_keeps (emit src p.base.writes) p.edits [p.wire] p.wire wireKept (.head _) wireBound
          have installed := p.base.published.2.2.1
          change p.wire.bytes (emit src p.base.writes) = interp.push 0 at installed
          change Interpreter.counted ((p.oldName.getD p.wire).bytes (emit src (p.base.writes ++ p.edits))) = interp
          rw [ho]; simp only [Option.getD_none]; rw [emit,List.foldl_append]; change Interpreter.counted (p.wire.bytes (emit (emit src p.base.writes) p.edits)) = interp
          rw [kept,installed,drop_zero]
      · change eval p.file (carriers p.file.size fetch) = eval src (carriers src.size fetch)
        rw [by_areas,by_areas]
        change (tableSource p.file).map _ = (tableSource src).map _
        rw [fromSome roots,oldT]
        exact congrArg Except.ok (same_bytes (fun a m => keeps a (List.mem_append_left _ m)))⟩
  else none

/-- The dependent file operation publishes only the named and opaque carrier promises here. -/
def derive? (src path interp : ByteArray) (room : Nat) (held : List Area := []) :
    Option { out : ByteArray // Interpreter.named out = .ok interp ∧
      (carriers out.size fetch).run.run out = (carriers src.size fetch).run.run src } := do
  let p ← assignment? src path interp room held
  let ⟨proof⟩ ← certificate? p
  return ⟨p.file,proof⟩

end SectionAssignment
