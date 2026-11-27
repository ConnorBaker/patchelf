import IndependentAcquisition
import CarrierAssignments
import CarrierEvaluation

namespace IndependentFile
open Editor Editor.Header Editor.ResolutionNote Acquisition DedicatedReads IndependentNote
open CarrierEvaluation

/-- The opaque carrier interpretation after the directory has been decoded. -/
def payloads (src : ByteArray) (ss ps : Array Entry) : Carriers ByteArray :=
  ((ss.toList.filter (·.kind == 7)).map (·.file.bytes src),
    (ps.toList.filter (·.kind == 4)).map fun p => (p.file.bytes src,pageSizes.map (memory src ps p)))

private theorem payloads_read (out : ByteArray) (ss ps : Array Entry) (domain : contiguous out.size ps) :
    eval out (CarrierAssignments.packets out.size ss ps memoryOrigin) = .ok (payloads out ss ps) := by
  unfold CarrierAssignments.packets payloads
  simp only [eval_bind,eval_mapM,eval_fetch,eval_optional,eval_pure]
  have liftList {α β : Type} (xs : List α) (f : α → β) :
      (xs.mapM fun a => (Except.ok (ε := String) (f a))) = .ok (xs.map f) := List.mapM_pure ..
  simp only [liftList,bind,Except.bind]
  congr 2
  apply List.map_congr_left
  intro p hp
  congr 1
  exact List.map_congr_left fun q hq => (memory_at domain hp hq).symm

def quiet (size : Nat) (f : Format) (ps : Array Entry) (cells : Claims) :=
  ps.toList.all fun r => !(active ps r) || pageSizes.all fun q =>
    !(compatible ps q) || (memoryOrigin size ps r q).any fun a =>
      cells.any fun (b,bytes) => b.pos == a.pos && b.len == a.len && (scan f bytes r.alignment).1.isEmpty

private theorem quietRow (out : ByteArray) (valid : quiet out.size (format out) ps cells)
    (bound : ∀ x ∈ cells, x.1.bytes out = x.2) (hp : p ∈ ps.toList) (hq : q ∈ pageSizes)
    (active : compatible ps q) : recognized out ps q p = some none := by
  have h := List.all_eq_true.mp valid p hp
  cases eligible : IndependentNote.active ps p
  · simp [recognized,eligible]
  · simp only [eligible,Bool.not_true,Bool.false_or,List.all_eq_true] at h
    obtain ⟨a,root,⟨b,bytes⟩,hb,⟨pos,len⟩,absent⟩ := (by
      simpa [active,Option.any_eq_true,List.any_eq_true] using h q hq :
        ∃ a, memoryOrigin out.size ps p q = some a ∧ ∃ z ∈ cells,
          (z.1.pos = a.pos ∧ z.1.len = a.len) ∧ (scan (format out) z.2 p.alignment).1 = [])
    obtain rfl : b = a := by cases b; cases a; simp_all
    have raw := from_origin root
    rw [bound (b,bytes) hb] at raw
    simp [recognized,eligible,raw,absent]

private theorem noFirst (out : ByteArray) (valid : quiet out.size (format out) ps cells)
    (bound : ∀ x ∈ cells, x.1.bytes out = x.2)
    (hq : q ∈ pageSizes) (active : compatible ps q) :
    first out ps q ps.toList = some none := by
  suffices ∀ xs, (∀ p ∈ xs, p ∈ ps.toList) → first out ps q xs = some none from this _ (fun _ m => m)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons p xs ih =>
    intro part
    simp [first,quietRow out valid bound (part _ (.head _)) hq active,ih (fun r m => part r (.tail _ m))]

def loaderAbsent (ps : Array Entry) : List (Option (Option ByteArray)) :=
  pageSizes.map fun q => if compatible ps q then some none else none

theorem observe_of_cells {out : ByteArray} {ss ps : Array Entry} {labels : Entry}
    (dir : readDirectory out = .ok ((pt,ps),(st,ss)))
    (scope : Section.inSections out ss = .ok (ss,labels.file.bytes out))
    (absent : Section.Scope.lookup? (ss,labels.file.bytes out) sectionName = .ok none)
    (domain : contiguous out.size ps) (silent : quiet out.size (format out) ps cells)
    (bound : ∀ x ∈ cells, x.1.bytes out = x.2)
    (opaqueBytes : eval out (CarrierAssignments.packets out.size ss ps memoryOrigin) = .ok target) :
    observe out = some ⟨none,loaderAbsent ps,target⟩ := by
  have rawTarget : payloads out ss ps = target := Except.ok.inj ((payloads_read out ss ps domain).symm.trans opaqueBytes)
  have pages : (pageSizes.mapM fun q => if compatible ps q then some <$> first out ps q ps.toList
      else pure (none : Option (Option ByteArray))) = some (loaderAbsent ps) := by
    unfold loaderAbsent
    suffices ∀ xs : List Nat, (∀ x ∈ xs, x ∈ pageSizes) →
        (xs.mapM fun q => if compatible ps q then some <$> first out ps q ps.toList else some none) =
          some (xs.map fun q => if compatible ps q then some none else none) from this _ (fun _ m => m)
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons q xs ih =>
      intro m
      rw [List.mapM_cons,ih (fun y h => m y (.tail _ h))]
      cases act : compatible ps q <;> simp [act,noFirst out silent bound (m _ (.head _))]
  change (pageSizes.mapM fun q => if compatible ps q then some <$> first out ps q ps.toList else some none) = _ at pages
  unfold observe
  simp only [dir,scope,absent,Except.toOption,bind,Option.bind_some,Option.map_none,pages,pure]
  exact congrArg (fun v => some (Meaning.mk none (loaderAbsent ps) v)) rawTarget

end IndependentFile
