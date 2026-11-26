import FrameStream
import OccurrenceErase

namespace FrameAgreement
open Editor.Header Editor.ResolutionNote FrameStream

private theorem read4 (f : Format) (b : ByteArray) (p k : Nat) (fit : p+12 ≤ b.size) (within : k+4 ≤ 12) :
    f.read (b.extract p (p+12)) k 4 = f.read b (p+k) 4 := by
  have sz : (b.extract p (p+12)).size = 12 := by simp [ByteArray.size_extract,Nat.min_eq_left fit]
  have cell (j : Nat) (h : j < 4) : (b.extract p (p+12))[k+j]! = b[(p+k)+j]! := by
    simp (disch := omega) [getElem!_pos,ByteArray.getElem_extract,Nat.add_assoc]
  have bound : p+k+4 ≤ b.size := by omega
  simp only [Format.read,word,sz,Nat.not_lt_of_ge within,Nat.not_lt_of_ge bound,ite_false]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceDiv,List.range'_succ,List.range'_zero,List.forIn_cons,List.forIn_nil]
  have z : (b.extract p (p+12))[k]! = b[p+k]! := by simpa using cell 0 (by decide)
  cases f.big <;> simp (disch := decide) [z,cell,bind,pure,Except.bind,Except.pure]

private def projectAt (project : Area → Area → ByteArray → α) (p : Nat) (r : Record) :=
  project ⟨p,r.shape.width⟩ ⟨p+r.shape.data.pos,r.shape.data.len⟩ (r.shape.data.bytes r.raw)

/-- Recover a selected frame's offset by summing the widths of every preceding frame,
    including frames belonging to other owners. -/
def answers (project : Area → Area → ByteArray → α) (named : Bool) : Nat → List Record → List α
  | _, [] => []
  | p, r :: rs =>
    let width := r.shape.width
    let rest := answers project named (p+width) rs
    if named || r.selected then projectAt project p r :: rest else rest

def projectScan (project : Area → Area → ByteArray → α) (f : Format) (b : ByteArray) (a : Nat) (named : Bool) :=
  let s := decode f b a named
  (answers project named 0 s.rows,s.cursor)

private def step (project : Area → Area → ByteArray → α) (f : Format) (b : ByteArray) (a : Nat) (named : Bool)
    (s : Nat × List α) : ForInStep (Nat × List α) :=
  match one f b a s.1 with
  | none => .done s
  | some r =>
    let hits := if named || r.selected then projectAt project s.1 r :: s.2 else s.2
    let t := (s.1+r.shape.width,hits)
    if named then .done t else .yield t

private theorem steps (project : Area → Area → ByteArray → α) (f : Format) (b : ByteArray) (a : Nat) (named : Bool)
    (xs : List Nat) (p : Nat) (acc : List α) :
    let s := parse f b a named xs.length p
    forIn (m := Id) xs (p,acc) (fun _ t => step project f b a named t) =
      (s.cursor,(answers project named p s.rows).reverse ++ acc) := by
  induction xs generalizing p acc with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.forIn_cons,List.length_cons,parse,step]
    cases h : one f b a p with
    | none => simp [answers]; rfl
    | some r =>
      cases named <;> cases z : r.selected <;>
        simp [z,answers,List.append_assoc,bind,pure] at ih ⊢ <;> try rfl
      all_goals exact ih _ _

private def legacy (project : Area → Area → ByteArray → α) (f : Format) (b : ByteArray) (a : Nat) (named : Bool)
    (s : Nat × List α) : ForInStep (Nat × List α) := Id.run do
  let i := s.1
  let acc := s.2
  if i+12 > b.size then return .done (i,acc)
  let n := (f.read b i 4).toOption.getD 0
  let d := (f.read b (i+4) 4).toOption.getD 0
  let start := i+aligned (12+n) a
  if start+d > b.size then return .done (i,acc)
  let width := aligned (start-i+d) a
  let next := i+width
  let hit := named || ((f.read b (i+8) 4).toOption == some noteType && b.extract (i+12) (i+12+n) == owner)
  let advance := fun ys => if named then ForInStep.done (next,ys) else .yield (next,ys)
  return if hit then advance (project ⟨i,width⟩ ⟨start,d⟩ (b.extract start (start+d)) :: acc) else advance acc

private theorem step_eq (project : Area → Area → ByteArray → α) (f : Format) (b : ByteArray) (a : Nat)
    (h : 0 < a) (named : Bool) (s : Nat × List α) :
    legacy project f b a named s = step project f b a named s := by
  obtain ⟨p,acc⟩ := s
  by_cases hdr : p+12 ≤ b.size
  · let n := (f.read b p 4).toOption.getD 0
    let d := (f.read b (p+4) 4).toOption.getD 0
    let start := aligned (12+n) a
    let width := aligned (start+d) a
    let header : Shape := ⟨width,⟨start,d⟩,12+n,(f.read b (p+8) 4).toOption == some noteType⟩
    have sh : shape f a (b.extract p (p+12)) = header := by
      simp [shape,header,read4 f b p 0 hdr (by decide),read4 f b p 4 hdr (by decide),
        read4 f b p 8 hdr (by decide),n,d,start,width]
    have descStop : start+d ≤ width := aligned_ge _ _ h
    have nameStop : 12+n ≤ width :=
      Nat.le_trans (aligned_ge _ _ h) (Nat.le_trans (Nat.le_add_right start d) descStop)
    have ownerSlice : (b.extract p (p+width)).extract 12 (12+n) =
        b.extract (p+12) (p+12+n) := by
      simp [ByteArray.extract_extract,Nat.min_eq_left (Nat.add_le_add_left nameStop p),Nat.add_assoc]
    have descSlice : (b.extract p (p+width)).extract start (start+d) =
        b.extract (p+start) (p+start+d) := by
      simp [ByteArray.extract_extract,Nat.min_eq_left (Nat.add_le_add_left descStop p),Nat.add_assoc]
    by_cases room : p+start+d ≤ b.size
    · have seen : one f b a p = some ⟨b.extract p (p+width),header⟩ := by
        simp [one,guard,sh,header,hdr,Area.stop,← Nat.add_assoc,room]
      simp only [step,seen,header,projectAt,Record.selected,Area.bytes,Area.stop,ownerSlice,descSlice]
      simp [legacy,Nat.not_lt_of_ge hdr,
        ←show aligned (12+n) a = start from rfl,Nat.not_lt_of_ge room,Id.run,pure,n,d,start,width] at *
      split <;> split <;> simp_all
    · have seen : one f b a p = none := by simp [one,guard,sh,header,hdr,Area.stop,← Nat.add_assoc,room,bind,Option.bind,failure]
      simp [legacy,step,seen,Nat.not_lt_of_ge hdr,show b.size < p+start+d from Nat.lt_of_not_ge room,n,d,start]
  · simp [legacy,step,one,hdr,guard,Option.bind,bind,failure,Nat.lt_of_not_ge hdr]

theorem projection_eq (project : Area → Area → ByteArray → α) (f : Format) (b : ByteArray)
    (alignment : Nat) (named : Bool) :
    projectScan project f b alignment named =
      NoteProjection.scanWith f b alignment (fun frame data => project frame data (data.bytes b)) named := by
  let a := max 4 alignment
  let ticks := List.range' 0 (b.size/12)
  have len : ticks.length = b.size/12 := by simp [ticks]
  have h := steps project f b a named ticks 0 []
  rw [len] at h
  let done (s : Nat × List α) := (s.2.reverse,s.1)
  have normalize : max 4 alignment = a := rfl
  by_cases off : a &&& (a-1) != 0
  · simp only [projectScan,decode,NoteProjection.scanWith,normalize,off,ite_true]
    rfl
  · simp only [projectScan,decode,NoteProjection.scanWith,normalize,off,
      Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one,Nat.add_sub_cancel]
    change (answers project named 0 (parse f b a named (b.size/12) 0).rows,_) =
      done (forIn (m := Id) ticks (0,[]) (fun _ s => legacy project f b a named s))
    simp only [step_eq project f b a (by dsimp [a];omega) named,h,done,
      List.append_nil,List.reverse_reverse,Bool.false_eq_true,ite_false]

private theorem payloads (rs : List Record) (named : Bool) (p : Nat) :
    answers (fun _ _ b => b) named p rs =
      (rs.filter (fun r => named || r.selected)).map (fun r => r.shape.data.bytes r.raw) := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih => cases h : named || r.selected <;> simp [answers,projectAt,h,ih]

theorem scan_eq (f : Format) (b : ByteArray) (alignment : Nat) (named : Bool) :
    FrameStream.scan f b alignment named = Editor.ResolutionNote.scan f b alignment named := by
  rw [NoteProjection.scan_eq,← projection_eq (fun _ _ d => d)]
  simp [FrameStream.scan,projectScan,payloads]

/-- The entire option-valued, single-frame election accepts the stream interpretation,
    including duplicate-hit refusal and the aligned-width check at EOF. -/
theorem frame_eq (f : Format) (b : ByteArray) (a : Nat) (d : ByteArray) (named : Bool) :
    OccurrenceErase.frame? f b a d named = (do
      match (projectScan (fun r _ payload => (r,payload)) f b a named).1 with
      | [] => return none
      | [(r,payload)] =>
        guard (payload == d && r.stop ≤ b.size)
        return some r
      | _ => none) := by
  simp only [projection_eq,OccurrenceErase.frame?]
  split <;> split <;> simp_all

end FrameAgreement
