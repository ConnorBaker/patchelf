import ElfTheory.FirstPath
import Batteries.Tactic.OpenPrivate

open Editor Editor.Header ElfTheory
open private fillPrefix from Editor.StringPool

namespace FittingReference

private theorem head_of_prefix {x : α} {l z : List α} (non : l ≠ []) (h : l <+: x::z) : x ∈ l := by
  obtain ⟨t,e⟩ := h
  cases l with
  | nil => contradiction
  | cons y ys => exact (List.cons.inj e).1 ▸ .head _

private theorem skip {key : List α} {x : α} (absent : x ∉ key) (right : List α) :
    key <:+: x :: right ↔ key <:+: right := by
  rw [List.infix_cons_iff]
  refine ⟨?_,Or.inr⟩
  rintro (h|h)
  · by_cases k : key = []
    · subst k; simp
    · exact (absent (head_of_prefix k h)).elim
  · exact h

/-- If the needle straddles this cut it contains the byte at the cut. -/
private theorem split {key : List α} {x : α} (absent : x ∉ key) (left right : List α) :
    key <:+: left ++ x :: right ↔ key <:+: left ∨ key <:+: right := by
  rw [List.infix_append_iff_ne_nil,skip absent]
  constructor
  · rintro (h | h | ⟨l,r,_,nr,eq,_,p⟩)
    · exact .inl h
    · exact .inr h
    · exact (absent (eq ▸ List.mem_append_right _ (head_of_prefix nr p))).elim
  · rintro (l|r)
    · exact .inl l
    · exact .inr (.inl r)

private theorem pad {key tail : List α} {x : α} (absent : x ∉ key) (n : Nat) :
    key <:+: List.replicate n x ++ tail ↔ key <:+: tail := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,skip absent] using ih

private theorem overwrite (pre old raw post : ByteArray) (size : raw.size = old.size) :
    raw.copySlice 0 (pre ++ old ++ post) pre.size raw.size = pre ++ raw ++ post := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_data,Nat.sub_zero,Nat.min_self,Nat.zero_add,ByteArray.extract_zero_size]
  have left : (pre ++ old ++ post).extract 0 pre.size = pre := by
    rw [ByteArray.append_assoc]; exact ByteArray.extract_append_eq_left rfl
  rw [left, ByteArray.extract_append_eq_right (by simp [size]) (by simp)]

private abbrev bytes (x : ByteArray) := x.data.toList

/-- With a fitted slot before the row table, a marker occurs iff at least one
    of the six listed parts contains it. Coordinates and
    immutable parts describe the original; the serialized rows are the planner's. -/
theorem fitting_occurrences (p : Addition.Plan src [name] (Addition.pathSelection force))
    (s : PathFitting.Slot src name) (stage : p.input.stage = s.writes)
    (pre mid table tail : ByteArray) (right : UInt8) (key : List UInt8)
    (source : src = pre.push 0 ++ s.old.push 0 ++ (mid.push 0 ++ table ++ (ByteArray.empty.push right ++ tail)))
    (start : s.pos = (pre.push 0).size)
    (tabpos : p.input.bound.root.named.file.pos = (pre.push 0 ++ s.old.push 0 ++ mid.push 0).size)
    (size : p.input.raw.size = table.size)
    (shorter : name.size < min s.free s.old.size) (z : 0 ∉ key) (x : 88 ∉ key) (r : right ∉ key) :
    key <:+: bytes p.rows.output ↔ key <:+: bytes pre ∨ key <:+: bytes name ∨
      key <:+: bytes (s.old.extract (min s.free s.old.size) s.old.size) ∨
      key <:+: bytes mid ∨ key <:+: bytes p.input.raw ∨ key <:+: bytes tail := by
  let post := mid.push 0 ++ table ++ (ByteArray.empty.push right ++ tail)
  have fit : emit src p.input.stage = pre.push 0 ++ StringPool.fillPath s.old name s.free ++ post := by
    rw [stage]; change (StringPool.fillPath s.old name s.free).copySlice 0 src s.pos _ = _
    rw [start]
    exact (congrArg (fun b => (StringPool.fillPath s.old name s.free).copySlice 0 b (pre.push 0).size _) source).trans
      (StringPool.fillPath_copy _ _ _ _ _)
  have file : p.rows.output = (pre.push 0 ++ StringPool.fillPath s.old name s.free ++ mid.push 0) ++
      p.input.raw ++ (ByteArray.empty.push right ++ tail) := by
    unfold Removal.FilePlan.output
    rw [p.located,p.encoded]
    change p.input.raw.copySlice 0 (emit src p.input.stage) p.input.bound.root.named.file.pos p.input.raw.size = _
    apply (congrArg (fun b => p.input.raw.copySlice 0 b _ _) fit).trans
    rw [tabpos]
    dsimp only [post]
    rw [show (pre.push 0 ++ s.old.push 0 ++ mid.push 0).size =
        (pre.push 0 ++ StringPool.fillPath s.old name s.free ++ mid.push 0).size by simp]
    apply Eq.trans _ (overwrite _ _ _ _ size)
    simp only [ByteArray.append_assoc]
  rw [file]
  simp only [bytes,StringPool.fillPath,fillPrefix,shorter,ite_true,ByteArray.data_append,ByteArray.data_push,
    Array.toList_append,Array.toList_push,ByteArray.data_empty,Array.toList_replicate,
    List.append_assoc,List.cons_append,List.nil_append]
  simp only [split z,split r,pad x]


structure Result (src name : ByteArray) (key : List UInt8) where
  file : ByteArray
  occurs : Bool
  pos : Nat
  free : Nat
  published : FirstPath.set? src name true = some file
  sound : key <:+: file.data.toList ↔ occurs = true

/-- All hypotheses are on the original and its assignment. The separate file
 comparison uses the ordinary publisher after this source witness succeeds. -/
def certify (src name : ByteArray) (key : List UInt8) : Option (Result src name key) := do
  let ⟨plan,winner⟩ ← (Addition.prepare? src [name] (Addition.pathSelection true)).attach
  let ⟨.ordinary true _,phase⟩ ← (Addition.pathAction? src name true).attach | none
  let o ← Removal.original? src
  let s ← PathFitting.acquire? src o 29 name
  let t := plan.input.bound.root.named.file
  let pre := src.extract 0 (s.pos-1)
  let mid := src.extract (s.pos+s.old.size+1) (t.pos-1)
  let tab := src.extract t.pos t.stop
  let right ← src[t.stop]?
  let tail := src.extract (t.stop+1) src.size
  if h : plan.input.stage = s.writes ∧
      src = pre.push 0 ++ s.old.push 0 ++ (mid.push 0 ++ tab ++ (ByteArray.empty.push right ++ tail)) ∧
      s.pos = (pre.push 0).size ∧ t.pos = (pre.push 0 ++ s.old.push 0 ++ mid.push 0).size ∧
      plan.input.raw.size = tab.size ∧ name.size < min s.free s.old.size ∧ 0 ∉ key ∧ 88 ∉ key ∧ right ∉ key ∧ (Addition.direct? src name true).isNone then
    let ⟨stage,source,start,table,size,small,z,x,r,unused⟩ := h
    have law := fitting_occurrences (force := true) plan s stage pre mid tab tail right key source start table size small z x r
    have published : FirstPath.set? src name true = some plan.rows.output := by
      apply FirstPath.prior
      simp [Addition.setPath?,phase,Addition.writePath?,Addition.pathSchedule?,
            Option.isNone_iff_eq_none.mp unused,winner,Addition.Input.writes,emit,
            Removal.FilePlan.output,plan.located,plan.encoded]
      exact ⟨_,rfl,by simp [List.foldl_append]⟩
    let suffix := s.old.extract (min s.free s.old.size) s.old.size
    if fresh : ¬key <:+: bytes pre ∧ ¬key <:+: bytes name ∧ ¬key <:+: bytes mid ∧
        ¬key <:+: bytes plan.input.raw ∧ ¬key <:+: bytes tail then
      have exactReading : key <:+: bytes plan.rows.output ↔ key <:+: bytes suffix := by
        simpa [Addition.pathSelection,suffix,fresh.1,fresh.2.1,fresh.2.2.1,fresh.2.2.2.1,fresh.2.2.2.2] using law
      return ⟨plan.rows.output,decide (key <:+: bytes suffix),s.pos,s.free,published,by simpa using exactReading⟩
    else none
  else none

end FittingReference

def main (args : List String) : IO UInt32 := do
  let [src,key,name,dest] := args | return 2
  let some found := FittingReference.certify (← IO.FS.readBinFile src) name.toUTF8 key.toUTF8.data.toList | return 1
  IO.println s!"marker={found.occurs} spelling-at={found.pos} retained suffix from +{found.free}"
  IO.FS.writeBinFile dest found.file
  return 0
