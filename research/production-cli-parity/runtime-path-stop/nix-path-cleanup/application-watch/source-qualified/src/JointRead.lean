import JointWords
import ProjectionReady
import StoredWatch

namespace Patchelf.Research.JointWatch
open Elf Elf.ClassView Elf.StoredNeeded Apps

structure Resources (src : ByteArray) (s : PathNameSource) (qs : Request) (text : ByteArray)
    (force : Bool) (p : Plan) (os : Origins) (count : Nat) : Prop where
  acquired : pathNameSource src = .ok (some s)
  prepared : plan src s qs text force = .ok p
  spans : origins src qs = .ok os
  slots : Licensed src p.words (os.flatMap Prod.snd)
  scrub : Licensed src p.cleanup p.protectedSpelling
  registered : (StoredObservation.registered src s acquired p.words count text force).isOk

theorem result (r : Resources src s qs text force p os count) :
    MappedPathSet.check src s text force (emit src p.words) = .ok (emit src p.words) ∧
    readWatch (emit src p.words) qs = readWatch src qs ∧
    (∀ w ∈ p.cleanup, w.1.bytes (emit src p.words) = w.2) := by
  have reg := r.registered
  cases h : StoredObservation.registered src s r.acquired p.words count text force with
  | error e => simp [h,Except.isOk,Except.toBool] at reg
  | ok cert =>
    obtain ⟨_,_,_,_,checked⟩ := cert.down
    obtain ⟨v,header,projected⟩ := StoredObservation.projection_ready r.registered
    have after := observed_emit header projected r.spans r.slots
    refine ⟨checked,?_,fun ⟨span,bytes⟩ hw => emit_word r.slots (List.mem_append_right _ hw)⟩
    by_cases hq : qs.isEmpty
    · simp [readWatch,elected,hq,sampled,Functor.map,Except.map]
    · have before : observe src qs = .ok (sampled src os) := by
        simp [observe,r.spans,Functor.map,Except.map]
      simpa [readWatch,elected,hq,observe] using after.trans before.symm

def qualify (src : ByteArray) (s : PathNameSource) (hs : pathNameSource src = .ok (some s))
    (qs : Request) (text : ByteArray) (force : Bool) :
    Except String {q : Plan × Origins × Nat // Resources src s qs text force q.1 q.2.1 q.2.2} := do
  let ⟨p,hp⟩ ← marked (plan src s qs text force)
  let ⟨o,ho⟩ ← marked (origins src qs)
  let ⟨slots⟩ ← Soname.demand (Licensed src p.words (o.flatMap Prod.snd)) "application read conflicts with path assignments"
  let ⟨scrub⟩ ← Soname.demand (Licensed src p.cleanup p.protectedSpelling) "cleanup writes conflict"
  let ⟨first,_⟩ ← stored s.linked[0]?
  let count := first.rows.size
  let ⟨_,read⟩ ← marked (StoredObservation.registered src s hs p.words count text force)
  return ⟨(p,o,count),hs,hp,ho,slots,scrub,
    by simp [read,Except.isOk,Except.toBool]⟩
end Patchelf.Research.JointWatch
