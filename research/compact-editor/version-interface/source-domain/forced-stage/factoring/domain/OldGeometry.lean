import TraceResources
import GeometryInclusion
open Editor Header Dynamic Acquisition FileReading NeededGeometry
open private Row Row.tag geometryOwners geometryLoad geometryQuery unique rowsAt Image Image.strtab from Editor.Dynamic

namespace ResidentDomain
theorem fromGuards {src tabs f dyn str p l load pos v n} (q : Window src f dyn.file)
    (hd : readDirectory src = .ok tabs) (ho : eval src (geometryOwners tabs) = .ok (f,dyn,str))
    (hp : unique ((q.active q.old).filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p)
    (hl : unique ((q.active q.old).filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l)
    (hload : eval src (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l) = .ok load)
    (bounds : n < 256^f.width ∧ pos+v.size ≤ src.size ∧ q.pos+(f.encode n f.width).size ≤ src.size)
    (free : directoryFree src pos v.size ∧ directoryFree src q.pos (f.encode n f.width).size)
    (keep : preserves src [dyn.file] [(pos,v)] ∧ preserves src [str.file] (assignment q pos v n) ∧ str.file.stop ≤ src.size)
    (traces : Fit.Local.permits (geometryOwners tabs).run src (assignment q pos v n) ∧
        Fit.Local.permits (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run src (assignment q pos v n)) :
    (Wheel.predicted src (assignment q pos v n)).isSome := by
  let ws := assignment q pos v n
  let out := emit src ws
  have dir := (dirs pos q.pos v (f.encode n f.width) bounds.2.1 bounds.2.2 free.1 free.2).trans hd
  have ptr := (q.unchangedOwners n q.old 5 (by decide)) ▸ hp
  have len := (q.unchangedOwners n q.old 10 (by decide)) ▸ hl
  have own := (Fit.Local.same _ _ _ traces.1).trans ho
  have active := q.written pos v n bounds.1 keep.1
  have ownerLoad := (Fit.Local.same _ _ _ traces.2).trans hload
  have good := fromStages own active ptr len ownerLoad
  have lowP := of_decide_eq_true (Bool.and_eq_true_iff.mp free.1).1
  have lowQ := of_decide_eq_true (Bool.and_eq_true_iff.mp free.2).1
  change 64 ≤ pos at lowP
  change 64 ≤ q.pos at lowQ
  have bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size := by simpa [ws,assignment] using bounds.2
  have fixed : preserves src [⟨0,64⟩] ws = true := by
    simp only [ws,assignment,preserves,List.all_cons,List.all_nil,Bool.and_true]
    change ((_ || _) && (_ || _)) = true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.or_eq_true_iff.mpr;left;apply decide_eq_true
      change min (pos+v.size) 64 ≤ max pos 0;omega
    · apply Bool.or_eq_true_iff.mpr;left;apply decide_eq_true
      change min (q.pos+(f.encode n f.width).size) 64 ≤ max q.pos 0;omega
  apply Wheel.prediction_complete src ws tabs bounded (by omega) fixed dir good keep.2.2
  change eval out (geometryOwners tabs) = _ at own
  change rowsAt f dyn.file (dyn.file.bytes out) = _ at active
  change ∀ a ∈ trace out (geometryQuery tabs), _
  rw [stages own active ptr len]
  intro a ha
  rcases List.mem_append.mp ha with old | next
  · exact frameBounds _ _ _ traces.1 _ old
  · rcases List.mem_cons.mp next with rfl | rest
    · exact q.room
    · exact frameBounds _ _ _ traces.2 _ rest
end ResidentDomain
