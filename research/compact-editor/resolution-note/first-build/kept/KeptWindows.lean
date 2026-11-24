import VersionFields
import Editor.ResolutionNote
import Batteries.Tactic.OpenPrivate
open Editor Header ResolutionNote
open private Editor.ResolutionNote.insert checked from Editor.ResolutionNote

namespace CacheFlag
private theorem exBind {x : Except String α} {k : α → Except String β} {out}
    (ok : (x >>= k) = .ok out) : ∃ a, x = .ok a ∧ k a = .ok out := by
  cases x <;> simp_all [bind,Except.bind]

private theorem guardL {p : Prop} [Decidable p] {next : Except String α} {out msg} (ok : (if p then next else .error msg) = .ok out) : p ∧ next = .ok out := by
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction
private theorem guardR {p : Prop} [Decidable p] {next : Except String α} {out msg} (ok : (if p then .error msg else next) = .ok out) : ¬p ∧ next = .ok out := by
  split at ok
  · contradiction
  · exact ⟨by assumption, ok⟩
theorem insertedSections {src desc pg out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (ok : Editor.ResolutionNote.insert src desc pg = .ok out) : e.file.bytes out = e.file.bytes src := by
  unfold Editor.ResolutionNote.insert at ok
  obtain ⟨_,ok⟩ := guardL ok
  obtain ⟨tables,q2,ok⟩ := exBind ok
  have same := Except.ok.inj (q2.symm.trans dir)
  subst tables
  obtain ⟨names,q3,ok⟩ := exBind ok
  obtain ⟨_,ok⟩ := guardR ok
  obtain ⟨retained,q5,ok⟩ := exBind ok
  obtain ⟨flags,q6,ok⟩ := exBind ok
  obtain ⟨_,ok⟩ := guardL ok
  obtain ⟨⟨support,observed⟩,q7,ok⟩ := exBind ok
  obtain ⟨⟨pos,va,plan⟩,q8,ok⟩ := exBind ok
  obtain ⟨frame,ok⟩ := guardL ok
  obtain ⟨⟨_,after⟩,q10,ok⟩ := exBind ok
  let complete := fun (p : Entry) a => covered ps p && p.extent == p.file.len &&
    (scan (format src) (p.file.bytes src) a).2 == p.file.len
  let note := ps.find? fun p => p.kind == 4 && p.alignment ≤ 4 && complete p 4
  let choice := if note.isNone && ps.any (·.kind == 4) then after.back?.filter (·.kind == 4) else
    after.find? (fun p => p.kind == 4 && note.all (fun n => p.file == n.file && p.va == n.va))
  cases hChoice : choice with
  | none =>
    simp only [choice,note,complete] at hChoice
    simp only [hChoice] at ok
    contradiction
  | some ph =>
    simp only [choice,note,complete] at hChoice
    simp only [hChoice] at ok
    obtain ⟨_,ok⟩ := guardL ok
    obtain ⟨second,ok⟩ := guardL ok
    obtain ⟨⟨_,final⟩,_,ok⟩ := exBind ok
    cases choose : final.find? (·.base == ph.base) with
    | none => simp [choose,throw] at ok
    | some ph2 =>
      simp only [choose] at ok
      obtain ⟨payloads,_,ok⟩ := exBind ok
      obtain ⟨_,ok⟩ := guardL ok
      have published := Except.ok.inj ok
      rw [← published]
      have original : e.file ∈ ((ss.toList.filter (·.kind != 8)).map (·.file)) :=
        List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨member,by simpa using kind⟩,rfl⟩
      have first := OldStorage.emit_keeps _ _ _ e.file frame (by simp [original]) room
      have last := OldStorage.emit_keeps _ _ _ e.file second (by simp [original]) (Nat.le_trans room (Fit.emit_grows _ _))
      exact last.trans first
private theorem witnessError {x : E α} (h : x = .error msg) :
    Dynamic.witness x = .error msg := by cases h; rfl

/-- A successful cache phase retains the original fixed window of each in-bounds
    file-backed section, including when an equal descriptor makes the phase an identity. -/
theorem publishesSections {src desc pg out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (built : publish src desc pg = .ok out) : e.file.bytes out = e.file.bytes src := by
  cases first : inspect src with
  | error err => simp [publish,checked,witnessError first,bind,Except.bind] at built; contradiction
  | ok value =>
    by_cases same : value = ⟨some (some desc),[desc]⟩
    · subst value
      rw [publish_same pg first] at built
      cases built; rfl
    · cases clean : (value == ⟨none,[]⟩) with
      | false =>
        simp only [publish,checked,Dynamic.witness_ok first,bind,Except.bind,dite_eq_right same,clean] at built
        contradiction
      | true =>
        cases written : Editor.ResolutionNote.insert src desc pg with
        | error err =>
          simp only [publish,checked,Dynamic.witness_ok first,bind,Except.bind,dite_eq_right same,clean,written] at built
          contradiction
        | ok body =>
          have held := insertedSections dir member kind room written
          cases fresh : inspect body with
          | error err =>
            simp only [publish,checked,Dynamic.witness_ok first,bind,Except.bind,dite_eq_right same,clean,written,witnessError fresh] at built
            contradiction
          | ok view =>
            by_cases placed : view = ⟨some (some desc),[desc]⟩
            · simp only [publish,checked,Dynamic.witness_ok first,bind,Except.bind,dite_eq_right same,clean,written,Dynamic.witness_ok fresh,dite_eq_left placed] at built
              have hb : body = out := Except.ok.inj built
              simpa only [← hb] using held
            · simp only [publish,checked,Dynamic.witness_ok first,bind,Except.bind,dite_eq_right same,clean,written,Dynamic.witness_ok fresh,dite_eq_right placed] at built
              contradiction
end CacheFlag
#print axioms CacheFlag.publishesSections
