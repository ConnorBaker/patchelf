import GrowthGeometry
import TraceResources
import GeometryInclusion
open Editor Header Dynamic Acquisition FileReading
open private Image Image.strtab Image.dynamic Image.load Image.pool Row geometryOwners geometryLoad geometryQuery programFor unique backing require from Editor.Dynamic
open private traces fetchTrace fetched liftTrace lifted pureTrace from TraceResources
open ResidentDomain
namespace TableTransport
private theorem ownerTrace (b : ByteArray) (ph sh : Area) (ps ss : Array Entry) (dyn str prog : Entry)
    (single : ss.toList.filter (·.kind == 6) = [dyn]) (link : ss[dyn.info]? = some str)
    (program : programFor ps dyn = .ok (some prog)) :
    trace b (geometryOwners ((ph,ps),(sh,ss))) = [⟨0,6⟩] := by
  simp only [geometryOwners,traces,fetchTrace,fetched,liftTrace,lifted,single,unique,link,program]
  simp [traces,pureTrace,liftTrace,lifted,require]
  split <;> rfl
private theorem loadTrace (b : ByteArray) (ph sh header : Area) (ps ss : Array Entry) (dyn str ld dl : Entry)
    (ptr len : Row) (a : backing ps str = .ok ld) (c : backing ps dyn = .ok dl) (limit : Nat)
    (bound : str.file.stop ≤ limit) (live : 0 < str.file.len) :
    ∀ x ∈ trace b (geometryLoad ((ph,ps),(sh,ss)) header dyn str ptr len), x.stop ≤ limit := by
  simp only [geometryLoad,traces,liftTrace,lifted,a,c,List.nil_append]
  intro x h
  simp only [require] at h
  split at h <;> simp only [fetchTrace,fetched,pureTrace,List.mem_append,List.mem_singleton,
    List.not_mem_nil] at h
  · rcases h with rfl | rfl | bad
    · simp only [Area.stop] at bound ⊢; omega
    · simp only [Area.stop] at bound ⊢; omega
    · split at bad <;> contradiction

open private owners from GrowthGeometry
open private Image Row.tag locatedRows rowsAt image from Editor.Dynamic

private theorem ownerSpan {src ws original v n z} (ok : owners src ws original v n = some z) :
    trace (emit src ws) (geometryOwners (proposal v n original)) = [⟨0,6⟩] := by
  unfold owners at ok
  obtain ⟨⟨_,_,_,one,link,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨p,hp⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases p with
  | none => contradiction
  | some p =>
    obtain ⟨⟨sections⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨programs⟩,_,_⟩ := Option.bind_eq_some_iff.mp ok
    apply ownerTrace _ _ _ _ _ (Image.dynamic v) (TypedRows.relocate (Image.strtab v) (Image.load v).file.stop (Image.load v).file.stop n) p
    · exact sections.trans one
    · simp [grow,link]
    · unfold programFor at hp ⊢
      change ((original.1.2.map (grow (Image.load v) (Image.strtab v) n true)).toList.filter (·.kind == 2)) = _ at programs
      rw [programs]; exact hp

private theorem directoryRoom {src ws n z} (ok : directories src ws n = some z) :
    (∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [⟨0,64⟩] ws = true := by
  unfold directories at ok
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨b,h,s⟩,_,_⟩ := Option.bind_eq_some_iff.mp next
  exact ⟨b,h,s⟩

private theorem ended {src ws v old size k z} (ok : TailGrowth.stopped src ws v old size k = some z) :
    (Image.dynamic v).file.stop ≤ src.size := by
  unfold TailGrowth.stopped at ok
  obtain ⟨_,passed,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold TailGrowth.stoppedWithWords at passed
  obtain ⟨⟨rows,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp passed
  cases h : rows.getLast? with
  | none => simp [h] at next
  | some last =>
    rcases last with ⟨_|k,val⟩
    · simp only [h] at next
      obtain ⟨⟨_,_,_,bound⟩,_,_⟩ := Option.bind_eq_some_iff.mp next
      exact bound
    · simp [h] at next

private theorem payloadRoom {src ws p raw z} (ok : TailGrowth.fieldAt src ws p raw = some z) :
    p+raw.size ≤ src.size := by
  unfold TailGrowth.fieldAt at ok
  obtain ⟨⟨_,room,_⟩,_,_⟩ := Option.bind_eq_some_iff.mp ok
  exact room
set_option maxHeartbeats 1000000 in
theorem prediction_from_origin {src ws table v pool old dir resource result}
    (directoriesOk : directories src ws pool.size = some resource)
    (shape : structuralRows src ws table v pool old dir = some result) : (Wheel.predicted src ws).isSome := by
  obtain ⟨bounded,head,fixed⟩ := directoryRoom directoriesOk
  have valid := result.2.2.down.1
  unfold structuralRows at shape
  obtain ⟨⟨owner⟩,elect,next⟩ := Option.bind_eq_some_iff.mp shape
  obtain ⟨⟨rows,_,scanned⟩,enough,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨ptr,selectPtr⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨len,selectLen⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨first⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨ld,second⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,_,_,_,positive,_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,raw,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  let tar := proposal v pool.size table
  let str := TypedRows.relocate (Image.strtab v) (Image.load v).file.stop (Image.load v).file.stop pool.size
  let out := emit src ws
  have span := ResidentDomain.stages owner scanned selectPtr selectLen
  have names := ownerSpan elect
  have stop := ended enough
  have room := payloadRoom raw
  have covered := loadTrace out table.1.1 table.2.1 ⟨0,(format src).headerSize⟩ tar.1.2 tar.2.2
    (Image.dynamic v) str _ ld ptr len first second src.size room positive
  have inside : ∀ a ∈ (geometryQuery tar).run.spans out, a.stop ≤ src.size := by
    intro a ha
    rw [show (geometryQuery tar).run.spans out = _ from span,names] at ha
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | h
    · exact Nat.le_trans (by decide : 6 ≤ 64) head
    · exact stop
    · exact covered a h
  cases g : (geometryQuery tar).run.run out with
  | error msg => simp only [image,dir,bind,Except.bind] at valid; rw [show (geometryQuery tar).run.run out = _ from g] at valid; contradiction
  | ok img =>
    apply Wheel.prediction_complete src ws tar bounded head fixed dir g _ inside
    simp only [image,dir,bind,Except.bind] at valid
    rw [show (geometryQuery tar).run.run out = _ from g] at valid
    have selected := congrArg Image.strtab (Except.ok.inj valid)
    change Image.strtab img = str at selected
    rw [selected]
    exact room
end TableTransport
