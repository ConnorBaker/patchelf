import BuildOfferSnapshots
import AttachedBuildOffer

open Editor Editor.Header ElfTheory ElfTheory.CacheBuild ResolutionNote
namespace CacheMigration
set_option maxHeartbeats 1400000

/-- Every previously available source has the former grants as its initial sequence. -/
theorem common_sources {src desc : ByteArray} {d : Resources src} (h : Common.resources? src desc = some d) :
    ∃ tail, resources? src desc = some {d with grants := d.grants ++ tail} := by
  simp only [Common.resources?,bind,Option.bind_eq_some_iff] at h
  obtain ⟨o,ho,ns,hi,ds,hd,labels,hl,u,hg,last⟩ := h
  cases hr : ds.val.1.2.toList.filter (·.kind == 4) with
  | cons p ps =>
    refine ⟨[],?_⟩
    simp only [resources?,bind,ho,hi,hd,hl,hg,hr,Option.bind_some,List.append_nil]
    simpa only [hr] using last
  | nil =>
    simp only [hr,Option.bind_eq_some_iff,pure,Option.some.injEq] at last
    obtain ⟨ph,hph,sh,hsh,free,hf,_,pass,stored,hs,load,hload,_,geometry,g,⟨seen,read,rfl⟩,rfl⟩ := last
    simp only [List.cons_append,List.nil_append] at read
    simp only [resources?,bind,pure,ho,hi,hd,hl,hg,hr,hs,hph,hsh,hf,pass,hload,geometry,read,
      Option.bind_some,Option.toList_some,List.cons_append,List.nil_append,Option.some.injEq]
    exact ⟨_,rfl⟩

theorem common_first {src desc : ByteArray} {out : {v // Realizes src desc v}}
    (ok : Common.first src desc = some out) : first src desc = some out := by
  obtain ⟨d,had,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tail,expanded⟩ := common_sources had
  unfold first
  rw [expanded]
  change ((d.grants ++ tail).findSome? (fun g => g.submit src desc d)) = some out
  rw [List.findSome?_append, found]
  rfl

abbrev Former (src desc : ByteArray) := {out : ByteArray // ∃ i,
  some (state out) = requested (state src) desc (encode (format src) desc) i}

def tailGrant (src desc : ByteArray) (o : Removal.Original src) (dirs : Directories)
    (labels p : Entry) (i : Nat) (t : Tail) : Option Grant := do
  let (st,ss) := dirs.2
  let record := encode (format src) desc
  let body := p.file.bytes src ++ record
  guard (t.pos+body.size ≤ src.size)
  let rows ← (registration src src.size st ss.size labels p none t.pos t.va p.file.len record.size).toOption
  let later := t.writes++rows
  let spans := ((t.pos,body)::later).map fun (a,b) => Area.mk a b.size
  let other ← Removal.subscribers? src o.root o.rows spans
  return ⟨t.pos,body,later,other++(ss.toList.filter (·.kind != 8)).map (·.file)++
    (dirs.1.2.toList.filter fun q => ![1,6].contains q.kind).map (·.file),some i⟩

def oldTail (src desc : ByteArray) (o : Removal.Original src) (dirs : Directories)
    (labels p : Entry) (i : Nat) (answer : NoteState)
    (source : requested (state src) desc (encode (format src) desc) i = some answer)
    (t : Tail) : Option (Former src desc) := do
  let (st,ss) := dirs.2
  let record := encode (format src) desc
  let body := p.file.bytes src ++ record
  let rows ← (registration src src.size st ss.size labels p none t.pos t.va p.file.len record.size).toOption
  let later := t.writes++rows
  let ws := (t.pos,body)::later
  let spans := ws.map fun (a,b) => Area.mk a b.size
  let other ← Removal.subscribers? src o.root o.rows spans
  let held := other++(ss.toList.filter (·.kind != 8)).map (·.file)++
    (dirs.1.2.toList.filter fun q => ![1,6].contains q.kind).map (·.file)
  guard (room src body t.pos later held)
  let out := emit src ws
  let (_,after) ← (Section.rows out true).toOption
  guard (LoadMapping.agrees dirs.1.2 after)
  if h : state out = answer then return ⟨out,i,(congrArg some h).trans source.symm⟩ else none


theorem grant_shape {src desc : ByteArray} {o : Removal.Original src} {dirs : Directories}
    {labels p : Entry} {i : Nat} {t : Tail} {g : Grant}
    (h : tailGrant src desc o dirs labels p i t = some g) :
    g.origin = some i ∧ g.pos+g.body.size ≤ src.size := by
  simp only [tailGrant,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,pass,_,_,_,_,rfl⟩ := h
  exact ⟨rfl,by simpa [guard] using pass⟩

theorem absent_point {src desc : ByteArray} {o : Removal.Original src} (d : Resources src)
    (labels p : Entry) (i : Nat) (t : Tail) (miss : requested (state src) desc (encode (format src) desc) i = none) :
    ((tailGrant src desc o d.dirs labels p i t).bind fun g => (g.submit src desc d).map Subtype.val) = none := by
  cases made : tailGrant src desc o d.dirs labels p i t with
  | none => rfl
  | some g =>
    obtain ⟨origin,bound⟩ := grant_shape made
    rw [Option.bind_some,AttachedBuildOffer.same_offer src desc d g i origin bound]
    simp [AttachedBuildOffer.oldOffer,miss]

/-- Compare acquisition and checking even for offers either constructor rejects. -/
theorem point (src desc : ByteArray) (o : Removal.Original src) (d : Resources src)
    (labels p : Entry) (i : Nat) (t : Tail) (answer : NoteState)
    (source : requested (state src) desc (encode (format src) desc) i = some answer) :
    ((tailGrant src desc o d.dirs labels p i t).bind fun g => (g.submit src desc d).map Subtype.val) =
      (oldTail src desc o d.dirs labels p i answer source t).map Subtype.val := by
  let recd := encode (format src) desc
  have er : recd = encode (format src) desc := rfl
  change requested (state src) desc recd i = some answer at source
  let body := p.file.bytes src ++ recd
  have eb : body = p.file.bytes src ++ recd := rfl
  cases reg : (registration src src.size d.dirs.2.1 d.dirs.2.2.size labels p none t.pos t.va p.file.len recd.size).toOption with
  | none =>
    by_cases b : t.pos+body.size ≤ src.size <;> simp only [tailGrant,oldTail,←er,←eb,reg,guard,b,bind,pure,Option.bind_some,Option.bind_none,ite_true,ite_false] <;> rfl
  | some rows =>
    let later := t.writes++rows
    have el : later = t.writes++rows := rfl
    let spans := ((t.pos,body)::later).map fun (a,b) => Area.mk a b.size
    have es : spans = ((t.pos,body)::later).map fun (a,b) => Area.mk a b.size := rfl
    cases seen : Removal.subscribers? src o.root o.rows spans with
    | none =>
      by_cases b : t.pos+body.size ≤ src.size <;>
        simp only [tailGrant,oldTail,←er,←eb,reg,←el,←es,seen,guard,b,bind,pure,Option.bind_some,Option.bind_none,ite_true,ite_false] <;> rfl
    | some other =>
      let held := other++(d.dirs.2.2.toList.filter (·.kind != 8)).map (·.file)++
        (d.dirs.1.2.toList.filter fun q => ![1,6].contains q.kind).map (·.file)
      have eh : held = other++(d.dirs.2.2.toList.filter (·.kind != 8)).map (·.file)++
        (d.dirs.1.2.toList.filter fun q => ![1,6].contains q.kind).map (·.file) := rfl
      let g : Grant := ⟨t.pos,body,later,held,some i⟩
      by_cases bounded : t.pos+body.size ≤ src.size
      · have made : tailGrant src desc o d.dirs labels p i t = some g := by
          simp only [tailGrant,←er,←eb,guard,bounded,reg,←el,←es,seen,←eh,g,bind,pure,Option.bind_some,ite_true]
        rw [made,Option.bind_some,AttachedBuildOffer.same_offer src desc d g i rfl bounded]
        cases roomOK : room src body t.pos later held <;>
          simp only [AttachedBuildOffer.oldOffer,oldTail,g,Grant.writes,←er,←eb,reg,←el,←es,seen,←eh,
            source,roomOK,guard,bind,pure,Option.bind_some,Bool.false_eq_true,ite_true,ite_false]
        all_goals try rfl
        cases fresh : (Section.rows (emit src ((t.pos,body)::later)) true).toOption with
        | none => rfl
        | some result =>
          rcases result with ⟨raw,programs⟩
          by_cases pg : LoadMapping.agrees d.dirs.1.2 programs <;>
            by_cases ss : state (emit src ((t.pos,body)::later)) = answer <;>
              simp only [pg,ss,Bool.false_eq_true,ite_true,ite_false,Option.bind_some,Option.map_some,
                dite_eq_left, ] <;> rfl
      · simp only [tailGrant,oldTail,←er,←eb,reg,←el,←es,seen,←eh,room,bounded,guard,bind,pure,Option.bind_some,decide_false,Bool.false_and,Bool.false_eq_true,ite_false] <;> rfl

def tailChoices (src desc : ByteArray) (o : Removal.Original src) (dirs : Directories)
    (labels : Entry) (pi : Entry × Nat) :=
  (offers src dirs.1.2 dirs.2.2 dirs.1.1 dirs.2.1 pi.1 (encode (format src) desc).size).toList.flatten.filterMap
    (tailGrant src desc o dirs labels pi.1 pi.2)

def selectedChoice (src desc : ByteArray) (o : Removal.Original src) (dirs : Directories)
    (labels : Entry) (pi : Entry × Nat) : Option (Former src desc) := do
  let (p,i) := pi
  let record := encode (format src) desc
  let ⟨answer,h⟩ ← (requested (state src) desc record i).attach
  let ts ← offers src dirs.1.2 dirs.2.2 dirs.1.1 dirs.2.1 p record.size
  ts.findSome? (oldTail src desc o dirs labels p i answer h)

private theorem throughFlat (xs : List α) (f : α → List β) (k : β → Option γ) :
    (xs.flatMap f).findSome? k = xs.findSome? (fun x => (f x).findSome? k) := by
  rw [← List.head?_filterMap, List.filterMap_flatMap, List.head?_flatMap]
  simp only [List.head?_filterMap]

private theorem throughFilter (xs : List α) (f : α → Option β) (k : β → Option γ) :
    (xs.filterMap f).findSome? k = xs.findSome? (fun x => (f x).bind k) := by
  rw [← List.head?_filterMap, List.filterMap_filterMap, List.head?_filterMap]

theorem sameChoice (src desc : ByteArray) (o : Removal.Original src) (d : Resources src) (labels : Entry) (pi : Entry × Nat) :
    (tailChoices src desc o d.dirs labels pi).findSome? (fun g => (g.submit src desc d).map Subtype.val) =
    (selectedChoice src desc o d.dirs labels pi).map Subtype.val := by
  obtain ⟨p,i⟩ := pi
  simp only [tailChoices, selectedChoice]
  rw [throughFilter]
  cases req : (requested (state src) desc (encode (format src) desc) i).attach with
  | none =>
    cases ts : offers src d.dirs.1.2 d.dirs.2.2 d.dirs.1.1 d.dirs.2.1 p (encode (format src) desc).size with
    | none => simp only [bind,Option.toList_none,List.flatten_nil,List.findSome?_nil,Option.bind_none,Option.map_none]
    | some xs =>
      simp only [bind,Option.toList_some,List.flatten_cons,List.flatten_nil,List.append_nil,Option.bind_none,Option.map_none]
      exact List.findSome?_eq_none_iff.mpr (fun t _ => absent_point (o:=o) d labels p i t (Option.attach_eq_none_iff.mp req))
  | some a =>
    cases ts : offers src d.dirs.1.2 d.dirs.2.2 d.dirs.1.1 d.dirs.2.1 p (encode (format src) desc).size with
    | none => simp only [bind,Option.toList_none,List.flatten_nil,List.findSome?_nil,Option.bind_none,Option.bind_some,Option.map_none]
    | some xs =>
      simp only [bind,Option.toList_some,List.flatten_cons,List.flatten_nil,List.append_nil,
        Option.bind_some,List.map_findSome?,Function.comp_def]
      congr 1
      funext t
      exact point src desc o d labels p i t a.val a.property

theorem sameResidents (src desc : ByteArray) (o : Removal.Original src) (d : Resources src) (labels : Entry) (ps : List Entry) :
    ((ps.zipIdx.flatMap (tailChoices src desc o d.dirs labels)).findSome? (·.submit src desc d)).map Subtype.val =
      (ps.zipIdx.findSome? (selectedChoice src desc o d.dirs labels)).map Subtype.val := by
  simp only [List.map_findSome?, throughFlat,Function.comp_def]
  congr 1
  funext pi
  exact sameChoice src desc o d labels pi

/-- Selection of an occupied carrier preserves the exact emitted bytes. -/
theorem selected_first {src desc} {out} (good : Previous.first src desc = some out) :
    (first src desc).map Subtype.val = some out.val := by
  simp only [Previous.first,bind,Option.bind_eq_some_iff] at good
  obtain ⟨o,ho,ns,hi,dirs,hd,labels,hl,fl,hf,_,gated,pick⟩ := good
  obtain ⟨zero,bits,small,valid,limit⟩ := (show labels.va = 0 ∧ fl &&& 2 = 0 ∧
    dirs.2.2.size+1 < 0xff00 ∧ validDescriptor desc = true ∧ desc.size < 2^32 by simpa [guard,and_assoc] using gated)
  have gd : validDescriptor desc && decide (desc.size < 2^32) := by simp [valid,limit]
  have ge : (labels.va == 0 && fl &&& 2 == 0 && decide (dirs.2.2.size+1 < 0xff00)) = true := by simp [zero,bits,small]
  let res := dirs.1.2.toList.filter (·.kind == 4)
  change res.zipIdx.findSome? (selectedChoice src desc o dirs labels) = some out at pick
  cases resident : res with
  | nil => simp [resident] at pick
  | cons p ps =>
    let d : Resources src := ⟨dirs,hd,res.zipIdx.flatMap (tailChoices src desc o dirs labels)⟩
    have admitted : resources? src desc = some d := by
      have att := Option.attach_eq_some _ (⟨dirs,hd⟩ : { v // (readDirectory src).toOption = some v })
      have concrete : dirs.1.2.toList.filter (·.kind == 4) = p::ps := resident
      simp only [resources?,ho,hi,att,hl,hf,gd,ge,guard,ite_true,bind,pure,Option.bind_some,
        concrete,d,res,List.nil_append]
      rfl
    change Option.map Subtype.val ((resources? src desc).bind fun r => r.grants.findSome? (·.submit src desc r)) = _
    rw [admitted,Option.bind_some]
    calc
      _ = (res.zipIdx.findSome? (selectedChoice src desc o d.dirs labels)).map Subtype.val :=
        sameResidents src desc o d labels res
      _ = some out.val := by rw [show d.dirs = dirs from rfl, pick]; rfl

theorem common_public {src desc out} (accepted : Common.publish src desc = .ok out) :
    publish src desc = .ok out := by
  cases before : inspect src with
  | error _ => simp [Common.publish,before,bind,Except.bind] at accepted
  | ok original =>
    by_cases hs : original = ⟨some (some desc),[desc]⟩
    · simpa [publish,Common.publish,before,hs,bind,Except.bind] using accepted
    · by_cases empty : original = ⟨none,[]⟩
      · cases hit : Common.first src desc with
        | none => simp [Common.publish,before,empty,hit,bind,Except.bind,throw] at accepted
        | some x =>
          have same := common_first hit
          simpa [publish,Common.publish,before,hs,empty,hit,same,bind,Except.bind,pure,Except.pure] using accepted
      · simp [Common.publish,before,hs,empty,bind,Except.bind,throw] at accepted

theorem selected_public {src desc out} (accepted : Previous.publish src desc = .ok out) :
    publish src desc = .ok out := by
  cases before : inspect src with
  | error _ => simp [Previous.publish,before,bind,Except.bind] at accepted
  | ok original =>
    by_cases hs : original = ⟨some (some desc),[desc]⟩
    · simpa [publish,Previous.publish,before,hs,bind,Except.bind] using accepted
    · by_cases empty : original = ⟨none,[]⟩
      · cases hit : Previous.first src desc with
        | none => simp [Previous.publish,before,empty,hit,bind,Except.bind,throw] at accepted
        | some x =>
          obtain ⟨y,hy,ey⟩ := Option.map_eq_some_iff.mp (selected_first hit)
          simpa [publish,Previous.publish,before,hs,empty,hit,hy,ey,bind,Except.bind,pure,Except.pure] using accepted
      · simp [Previous.publish,before,hs,empty,bind,Except.bind,throw] at accepted
#print axioms selected_public
#print axioms common_public
#print axioms selected_first
#print axioms common_sources
end CacheMigration
