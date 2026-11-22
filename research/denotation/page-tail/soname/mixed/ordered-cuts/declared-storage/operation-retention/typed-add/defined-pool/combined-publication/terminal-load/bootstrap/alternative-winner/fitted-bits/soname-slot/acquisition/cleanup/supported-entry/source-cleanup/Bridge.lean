import CleanPlan
import ReifiedStored
import EntryAcquire
import RegisteredSource
open Patchelf Elf ClassView StoredNeeded MappedPathSet EntryObservation CLI LicensedFitting
namespace StoredCleanup
private theorem observes (b : ByteArray) (shift addr val : Nat)
    (seen : sample b = .ok (shift,addr,val)) :
    ∃ rs, RegisteredSource.bit b = .ok ((val >>> shift) &&& 1,rs) := by
  have h := (sameSample b).trans seen
  cases e : recorded b with
  | error err => simp [e,Functor.map,Except.map] at h
  | ok pair =>
    rcases pair with ⟨⟨i,a,v⟩,rs⟩
    simp only [e,Functor.map,Except.map,Except.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rs,by simp [RegisteredSource.bit,e,bind,Except.bind,pure,Except.pure]⟩

abbrev consumer := FileConsumer.withReads "entry exit" RegisteredSource.bit

structure Result (src text : ByteArray) (force : Bool) (area : Span) (wanted : ByteArray) where
  source : PathNameSource
  storedBytes : ByteArray
  out : ByteArray
  elected : pathNameSource src = .ok (some source)
  writer : stored src source (if force then 15 else 29) text = .ok storedBytes
  cleaned : cleanup src source storedBytes ((consumer.prepare src).1 storedBytes) = .ok out
  accepts : consumer.check src out = .ok ()
  slot : area.bytes out = wanted

def original (src text : ByteArray) (force : Bool) (area : Span) (wanted : ByteArray) :
    Except String (Result src text force area wanted) := do
  let ⟨(s,pre),orig,writer,_,_⟩ ← RealStored.original src text force
  let ⟨some (ws,rs),plan⟩ ← marked (cleanPlan src s pre ((consumer.prepare src).1 pre))
    | throw "inactive cleanup"
  let ⟨ok⟩ ← require' (Licensed pre ws rs) "incompatible cleanup assignments"
  let ⟨room⟩ ← require' (area.pos+area.len ≤ pre.size) "window outside candidate"
  let ⟨exactBytes⟩ ← require' (ModeVersions.assignedWindow pre ws area room = wanted) "different requested window"
  let obs ← entry pre ws
  let shift := observedBit obs.v.format (obs.codeAt.bytes pre)
  let ⟨(bit,spans),enrolled⟩ ← marked (RegisteredSource.bit src)
  let ⟨same⟩ ← require' ((obs.value >>> shift) &&& 1 = bit) "original entry bit differs"
  return ⟨s,pre,emit pre ws,orig,writer,by
    rw [cleanup_plan_all,plan]
    exact DynamicRows.write_useful ok,by
    apply (RegisteredSupport.accepted RegisteredSource.bit).2
    obtain ⟨rs,obsEq⟩ := observes _ _ _ _ (sample_emit obs)
    exact ⟨bit,spans,rs,enrolled,by simpa only [←same] using obsEq⟩,
    (ModeVersions.window_eq pre ws area room).trans exactBytes⟩

end StoredCleanup
#print axioms StoredCleanup.original
