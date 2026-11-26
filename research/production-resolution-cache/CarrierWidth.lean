import Editor.ResolutionView
namespace CarrierWidth
open Editor Editor.Header Editor.ResolutionNote

theorem le_mapped (src : ByteArray) (nominal : Area) (pos : Nat) (fits : pos + nominal.len ≤ src.size) :
    (nominal.bytes src).size ≤ ((Area.mk pos nominal.len).bytes src).size := by
  simp [Area.bytes,Area.stop,ByteArray.size_extract]
  omega

private theorem allM {xs : List α} {f : α → Except String β} {ys : List β}
    (h : xs.mapM f = .ok ys) (P : β → Prop) (step : ∀ x y, f x = .ok y → P y) :
    ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => simp [List.mapM_nil,pure,Except.pure] at h; subst ys; simp
  | cons x xs ih =>
    cases hx : f x <;> cases hr : xs.mapM f <;>
      simp_all [List.mapM_cons,bind,Except.bind,pure,Except.pure] <;> grind

theorem origin_width {ps : Array Entry} {p : Entry} {pos : Nat} {as : List Area}
    (elected : noteOrigins pos ps p = .ok as) : ∀ a ∈ as, a.len = p.file.len ∧ a.stop ≤ pos := by
  unfold noteOrigins at elected
  simp only [bind, Except.bind] at elected
  split at elected <;> simp_all
  split at elected <;> simp_all
  apply allM elected
  intro page a ha
  split at ha <;> simp [pure,Except.pure,throw] at ha
  rename_i a' h
  conv at h => lhs; whnf
  split at h <;> simp_all [Option.bind_eq_some_iff]
  obtain ⟨off,find,cell⟩ := h
  obtain ⟨l,_,selected⟩ := Array.exists_of_findSome?_eq_some find
  split at selected <;> simp_all [Area.stop]
  grind

/-- Every compatible page reading covers the declared width. Even a truncated
    nominal view is at most that long. Both readings come from the same header. -/
theorem mapped_bounds {src : ByteArray} {ps : Array Entry} {p : Entry} {worlds : List ByteArray}
    (reads : mappedNotes src ps p = .ok worlds) {b} (hit : b ∈ worlds) :
    (p.file.bytes src).size ≤ b.size := by
  unfold mappedNotes at reads
  cases h : noteOrigins src.size ps p with
  | error e => simp [h,bind,Except.bind] at reads
  | ok areas =>
    simp [h,bind,Except.bind,pure,Except.pure] at reads
    rw [← reads,List.mem_map] at hit
    obtain ⟨area,ha,rfl⟩ := hit
    obtain ⟨width,fits⟩ := origin_width h area ha
    rcases area with ⟨pos,n⟩
    simp [Area.stop] at width fits
    subst n
    exact le_mapped src p.file pos fits

open Acquisition
private abbrev eval (src : ByteArray) (x : Reading α) := x.run.run src

private theorem eval_bind (src : ByteArray) (x : Reading α) (k : α → Reading β) :
    eval src (x >>= k) = eval src x >>= fun a => eval src (k a) := by
  change Query.run src (Query.bind x.run _) = _
  rw [Query.run_bind]
  unfold eval
  cases x.run.run (View.source src) <;> rfl

private theorem eval_mapM (src : ByteArray) (xs : List α) (f : α → Reading β) :
    eval src (xs.mapM f) = xs.mapM (fun x => eval src (f x)) := by
  suffices ∀ ys acc, eval src (List.mapM.loop f ys acc) =
      List.mapM.loop (fun x => eval src (f x)) ys acc from this xs []
  intro ys
  induction ys with
  | nil => intro acc; rfl
  | cons y ys ih =>
    intro acc
    simp only [List.mapM.loop,eval_bind,ih]

private theorem bind_ok {x : Except String α} {k : α → Except String β} :
    (x >>= k) = .ok y ↔ ∃ a, x = .ok a ∧ k a = .ok y := by cases x <;> simp [bind,Except.bind]

private theorem eval_pure (src : ByteArray) (x : α) : eval src (pure x) = .ok x := rfl
private theorem eval_fetch (src : ByteArray) (a : Area) : eval src (fetch a) = .ok (a.bytes src) := rfl
private theorem eval_optional (src : ByteArray) (a : Option Area) :
    eval src (a.mapM fetch) = .ok (a.map (·.bytes src)) := by cases a <;> rfl

private theorem second (x : Query (Except String α)) (y : Query (Except String β)) (v : View) :
    (Query.run v (do return ((← x).toOption,(← y).toOption))).2 = (y.run v).toOption := by
  simp only [bind,Query.run_bind]; rfl

private theorem ok_of {x : Except String α} (h : x.toOption = some y) : x = .ok y := by
  cases x <;> simp_all [Except.toOption]

/-- Each nominal payload is a single file slice. Every present page is as wide
    as the area selected by the same program header. -/
theorem state_origin {src : ByteArray} {ss ps nominal pages}
    (observed : (state src).2 = some (ss,ps)) (carrier : (nominal,pages) ∈ ps) :
    ∃ a : Area, nominal = a.bytes src ∧ ∀ b, some b ∈ pages → b.size = a.len := by
  have h := ok_of ((second (reading src.size).run (carriers src.size fetch).run src).symm.trans observed)
  change eval src (carriers src.size fetch) = .ok _ at h
  simp only [carriers,eval_bind,bind_ok,eval_pure,eval_fetch,eval_mapM,Except.ok.injEq] at h
  obtain ⟨_,_,_,_,programs,_,_,_,segments,hm,e⟩ := h
  cases e
  apply allM hm (fun z => ∃ a : Area, z.1 = a.bytes src ∧ ∀ y, some y ∈ z.2 → y.size = a.len) ?_ _ carrier
  rintro p ⟨n,w⟩ step
  simp only [bind_ok,Except.ok.injEq,Prod.mk.injEq] at step
  obtain ⟨ys,hys,_,rfl,rfl,rfl⟩ := step
  refine ⟨p.file,rfl,?_⟩
  intro y hy
  apply allM hys (fun item => ∀ z, item = some z → z.size = p.file.len) ?_ _ hy y rfl
  intro page item hp z he
  rw [eval_optional] at hp
  subst item
  obtain ⟨area,found,rfl⟩ := Option.map_eq_some_iff.mp (Except.ok.inj hp)
  clear hp hy hys hm observed carrier
  conv at found => lhs; whnf
  split at found <;> simp_all [Option.bind_eq_some_iff]
  obtain ⟨off,find,rfl⟩ := found
  obtain ⟨l,_,selected⟩ := Array.exists_of_findSome?_eq_some find
  split at selected <;> simp_all
  simp [Area.bytes,Area.stop,ByteArray.size_extract]
  omega

theorem state_width {src : ByteArray} {ss ps nominal pages}
    (observed : (state src).2 = some (ss,ps)) (carrier : (nominal,pages) ∈ ps) :
    ∃ width, nominal.size ≤ width ∧ ∀ b, some b ∈ pages → b.size = width := by
  obtain ⟨a,rfl,all⟩ := state_origin observed carrier
  exact ⟨a.len,by simp [Area.bytes,Area.stop,ByteArray.size_extract]; omega,all⟩

/-- A marker retained by a nominal PT_NOTE still occurs contiguously in the
    complete file, at whichever location supplies the observed carrier. -/
theorem retained_infix {src : ByteArray} {ss ps nominal pages} {marker : List UInt8}
    (observed : (state src).2 = some (ss,ps)) (carrier : (nominal,pages) ∈ ps)
    (inside : marker <:+: nominal.data.toList) : marker <:+: src.data.toList := by
  obtain ⟨a,rfl,_⟩ := state_origin observed carrier
  apply inside.trans
  simp only [Area.bytes,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop]
  exact (List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix

theorem state_bounds {src : ByteArray} {ss ps nominal pages b}
    (observed : (state src).2 = some (ss,ps)) (carrier : (nominal,pages) ∈ ps) (hit : some b ∈ pages) :
    nominal.size ≤ b.size := by
  obtain ⟨w,h,all⟩ := state_width observed carrier
  exact all b hit ▸ h

-- Widths 1 and 2 both accommodate the nominal byte. A single row cannot declare both.
example : (∀ n ∈ [1,2], 1 ≤ n) ∧ ¬ ∃ w : Nat, 1 ≤ w ∧ ∀ n ∈ [1,2], n = w := by simp

end CarrierWidth
