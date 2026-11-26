import FrameAgreement

namespace EraseAgreement
open Editor.Header Editor.ResolutionNote FrameStream

private def hits (named : Bool) : Nat → List Record → List (Area × Record)
  | _, [] => []
  | p, r::rs =>
    let rest := hits named (p+r.shape.width) rs
    if named || r.selected then (⟨p,r.shape.width⟩,r)::rest else rest

private theorem projections (named : Bool) (p : Nat) (rs : List Record) :
    (hits named p rs).map Prod.snd = rs.filter (fun r => named || r.selected) ∧
    (hits named p rs).map (fun (a,r) => (a,r.shape.data.bytes r.raw)) =
      FrameAgreement.answers (fun a _ d => (a,d)) named p rs := by
  induction rs generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨rows,areas⟩ := ih (p+r.shape.width)
    cases h : named || r.selected <;>
      simp [hits,FrameAgreement.answers,h,rows,areas] <;> rfl

private def kept (named : Bool) (rs : List Record) :=
  rs.filter (fun r => !(named || r.selected))

private theorem untouched (h : hits named p rs = []) : kept named rs = rs := by
  have m := (projections named p rs).1
  rw [h,List.map_nil] at m
  apply List.filter_eq_self.mpr
  intro r hr
  have neg := List.filter_eq_nil_iff.mp m.symm r hr
  simpa [Bool.not_eq_true'] using neg

private theorem strip (f : Format) (b : ByteArray) (a n p : Nat) (named : Bool) :
    let s := parse f b a named n p
    ∀ area r, hits named p s.rows = [(area,r)] →
      p ≤ area.pos ∧ (r.shape.width ≤ r.raw.size ↔ area.stop ≤ b.size) ∧
        join (kept named s.rows) s.tail = b.extract p area.pos ++ b.extract area.stop b.size := by
  induction n generalizing p with
  | zero => simp [parse,hits]
  | succ n ih =>
    simp only [parse]
    split
    · simp [hits]
    next head read =>
      let q := p+head.shape.width
      let s := if named then (⟨[],q,b.extract q b.size⟩ : Stream) else parse f b a named n q
      have suffix : join s.rows s.tail = b.extract q b.size := by
        cases named
        · exact parse_rebuild f b a q n false
        · rfl
      have raw := raw_of_one read
      have bound : p ≤ b.size := by
        by_cases h : p ≤ b.size
        · exact h
        simp [one,guard,show ¬p+12 ≤ b.size by omega,bind,Option.bind,failure] at read
      intro area r found
      change hits named p (head::s.rows) = _ at found
      change _ ∧ _ ∧ join (kept named (head::s.rows)) s.tail = _
      cases elected : named || head.selected
      · have tailHit : hits named q s.rows = [(area,r)] := by simpa [hits,elected,q] using found
        have restLaw := ih q area r
        have tailIsParse : s = parse f b a named n q := by cases named <;> simp_all [s]
        rw [←tailIsParse] at restLaw
        obtain ⟨before,fit,out⟩ := restLaw tailHit
        refine ⟨by dsimp [q] at before; omega,fit,?_⟩
        change join (List.filter _ (head::s.rows)) s.tail = _
        simp only [List.filter_cons,elected,Bool.not_false,ite_true]
        change head.raw ++ join (kept named s.rows) s.tail = _
        rw [raw,out,← ByteArray.append_assoc,ByteArray.extract_append_extract]
        simp [Nat.min_eq_left (by omega : p ≤ p+head.shape.width),Nat.max_eq_right before,q]
      · simp only [hits,elected,ite_true,List.cons.injEq,Prod.mk.injEq] at found
        obtain ⟨⟨rfl,rfl⟩,empty⟩ := found
        have keep := untouched empty
        refine ⟨Nat.le_refl _,?_,?_⟩
        · simp [raw,ByteArray.size_extract,Area.stop]; omega
        · simp only [kept,List.filter_cons,elected,Bool.not_true,Bool.false_eq_true,ite_false]
          unfold kept at keep
          rw [keep,suffix]
          simp [q,Area.stop]


/-- Joining the retained frame sequence produces exactly the earlier interval subtraction,
    with the same no-change and refusal outcomes on every carrier. -/
theorem erase_eq (f : Format) (b : ByteArray) (a : Nat) (d : ByteArray) (named : Bool) :
    FrameStream.erase f b a d named = OccurrenceErase.remove f b a d named := by
  let s := decode f b a named
  have ⟨rows,areas⟩ := projections named 0 s.rows
  have single area r (h : hits named 0 s.rows = [(area,r)]) :
      (r.shape.width ≤ r.raw.size ↔ area.stop ≤ b.size) ∧
        join (kept named s.rows) s.tail = b.extract 0 area.pos ++ b.extract area.stop b.size := by
    simp only [s,decode] at h ⊢
    split at h
    · simp [hits] at h
    next valid =>
      simp only [valid]
      exact (strip f b (max 4 a) (b.size/12) 0 named area r h).2
  simp only [FrameStream.erase,Stream.erase,OccurrenceErase.remove,FrameAgreement.frame_eq,
    FrameAgreement.projectScan]
  have source : decode f b a named = s := rfl
  rw [source]
  rw [← rows,← areas]
  cases hh : hits named 0 s.rows with
  | nil => rfl
  | cons head rest =>
    obtain ⟨area,r⟩ := head
    cases rest with
    | cons other tail => obtain ⟨_,_⟩ := other; rfl
    | nil =>
      have ⟨fit,out⟩ := single area r hh
      change join (s.rows.filter (fun x => !(named || x.selected))) s.tail = _ at out
      simp [Bool.not_or] at out
      by_cases permitted : r.shape.data.bytes r.raw = d ∧ area.stop ≤ b.size <;>
        simp [fit,out,guard,permitted] <;> rfl

end EraseAgreement
