import ElfTheory.NeededRead
import ElfTheory.Spelling
import ElfTheory.Emit
import Std.Data.Iterators.Producers.Range
import Std.Data.Iterators.Lemmas.Producers.Range
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.Range.Polymorphic.Lemmas
import Init.Data.Range.Polymorphic.Fin

namespace ElfTheory.NeededPool
open Coordinates Editor.Header

abbrev Bytes := Request Nat UInt8
abbrev Slot := Nat × Nat

/-- A solution chooses a compatible contribution from every group of readings.
    Its changed bytes are funded by their original requests or by the initial frame. -/
def Covers (allowed : G → Bytes → Prop) (gs : List G) (q r : Bytes) : Prop :=
  Consistent r ∧ q ⊆ r ∧ (∀ g ∈ gs, ∃ a, allowed g a ∧ a ⊆ r) ∧
    (∀ d ∈ r, d ∈ q ∨ ∃ g ∈ gs, ∃ a, allowed g a ∧ d ∈ a)

private theorem Covers.cons (a : Bytes) (ha : allowed g a) (rest : Covers allowed gs (a ++ q) r) :
    Covers allowed (g :: gs) q r := by
  simp only [Covers,List.append_subset,List.mem_cons,List.mem_append] at rest ⊢
  grind

/-- A finite family of encodings for an original field, in its preferred order. -/
structure Offers where
  last : Nat
  atIndex : Fin (last + 1) → Option Bytes

def Offers.preferred (limit idx : Nat) (static : Bool) (offer : Bool → Nat → Option Bytes) : Offers :=
  let stored := if static then limit else 0
  ⟨stored + limit, fun i => if i.val == 0 then offer (!static) idx
    else if i.val ≤ stored then offer false (i.val-1) else offer true (i.val-1-stored)⟩

def Offers.allowed (g : Offers) (a : Bytes) := ∃ i, g.atIndex i = some a

private def Offers.first (g : Offers) {α : Type} (k : {a // g.allowed a} → Option α) : Option α :=
  (*...* : Std.Rii (Fin (g.last+1))).iter.findSome? fun i =>
    (g.atIndex i).attach.bind fun a => k ⟨a.val,i,a.property⟩

private theorem Offers.first_present (g : Offers) (k : {a // g.allowed a} → Option α) :
    (Offers.first g k).isSome ↔ ∃ a, (k a).isSome := by
  simp only [Offers.first,← Std.Iter.findSome?_toList,Std.Rii.toList_iter,List.findSome?_isSome_iff,
    Option.isSome_bind,Std.Rii.mem_toList,true_and,Option.any_eq_true]
  constructor
  · rintro ⟨_,_,_,ok⟩; exact ⟨_,ok⟩
  · rintro ⟨⟨a,i,h⟩,ok⟩; exact ⟨i,⟨a,h⟩,Option.mem_attach ..,ok⟩

private def visit : (gs : List Offers) → (q : Bytes) → Consistent q → Option {r // Covers Offers.allowed gs q r}
  | [], q, ok => some ⟨q,ok,List.Subset.refl _,by simp,by simp⟩
  | g :: gs, q, _ => Offers.first g fun ⟨a,ha⟩ =>
    if ok : Consistent (a ++ q) then (visit gs (a ++ q) ok).map fun r => ⟨r.val,Covers.cons _ ha r.property⟩ else none

def fromOffers (groups : List Offers) (q : Bytes) :=
  if paid : Consistent q then
    if groups.all (fun g => (Offers.first g fun _ => some ()).isSome) then visit groups q paid else none
  else none

/-- All finite original byte requests have a common interpretation. -/
def Compatible (gs : List Offers) (q : Bytes := []) : Prop :=
  ∃ f : Nat → UInt8, Satisfies q f ∧ ∀ g ∈ gs, ∃ a, g.allowed a ∧ Satisfies a f

theorem fromOffers_iff (gs : List Offers) (q : Bytes) : (fromOffers gs q).isSome ↔ Compatible gs q := by
  constructor
  · intro yes; obtain ⟨r,_⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨ok,hold,allowed,_⟩ := r.property
    have sat := (satisfies_update_iff r.val (fun _ => 0)).2 ok
    refine ⟨_,fun b hb => sat b (hold hb),?_⟩
    intro g hg; obtain ⟨a,mem,sub⟩ := allowed g hg; exact ⟨a,mem,fun b hb => sat b (sub hb)⟩
  · rintro ⟨f,paid,all⟩
    have nonempty := List.all_eq_true.mpr (fun g hg => (Offers.first_present g (fun _ => some ())).mpr (by
      obtain ⟨a,h,_⟩ := all g hg
      exact ⟨⟨a,h⟩,rfl⟩))
    rw [fromOffers,dite_eq_left (consistent_of_satisfies paid),ite_eq_left nonempty]
    clear nonempty
    induction gs generalizing q with
    | nil => rfl
    | cons g gs ih =>
      obtain ⟨a,offered,sat⟩ := all g (.head _)
      have next : Satisfies (a ++ q) f := List.forall_mem_append.mpr ⟨sat,paid⟩
      apply (Offers.first_present ..).mpr
      exact ⟨⟨a,offered⟩,by simpa [consistent_of_satisfies next] using ih _ next (fun k mk => all k (.tail _ mk))⟩

abbrev Layout := NeededRead.Layout
abbrev Name := ByteArray
private abbrev byte (src : ByteArray) (i : Nat) := src[i]?.getD 0
private def inside (a : Area) (i : Nat) := a.pos ≤ i && i < a.stop

/-- The pool window is relative to DT_STRTAB. Structural reads and subscriptions
    override every write permission, including overlaps with the operand words. -/
def writableBy (l : Layout) (sites : List α) (word : α → Slot) (w : Area) (keep : List Nat) (i : Nat) : Bool :=
  !keep.contains i && !l.frame.any (inside · i) &&
    (if inside l.pool i then inside w (i-l.pool.pos)
     else sites.any fun s => inside ⟨(word s).1,(word s).2⟩ i)

abbrev writable (l : Layout) (slots : List Slot) := writableBy l slots id

def readName (src : ByteArray) (pool : Area) (s : Slot) :=
  NeededRead.indexedName (fun _ => pool.bytes src) ⟨s.1,s.2⟩ (Word.readAt src)

def license (size : Nat) (cell : Nat → UInt8) (write : Nat → Bool) : Probe Nat UInt8 × UInt8 → Bool
  | (.inl i,b) => Editor.Header.licensedByte size cell write i b
  | (.inr k,b) => k == b

/-- Try the source's original selector first, then all other original pool positions in order. -/
private def prefer (len idx : Nat) (offer : Nat → Option Bytes) : Offers :=
  ⟨len,fun k => match k.val with
    | 0 => offer idx
    | i+1 => if i == idx then none else offer i⟩

private theorem prefer_iff (bound : ∀ i a, offer i = some a → i < len) :
    (prefer len idx offer).allowed a ↔ ∃ i, offer i = some a := by
  unfold Offers.allowed prefer
  rw [Fin.exists_fin_succ]
  simp only [Fin.val_zero,Fin.val_succ,Fin.exists_iff,beq_iff_eq]
  grind
theorem mappedNames {ps : List α} {old : α → Option β} {new : α → Option γ} {sub : β → γ}
    (h : ∀ i ∈ ps, ∃ x, old i = some x ∧ new i = some (sub x)) :
    ∃ xs, ps.mapM old = some xs ∧ ps.mapM new = some (xs.map sub) := by
  induction ps with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨x,hx,hy⟩ := h p (.head _)
    obtain ⟨xs,hs,ht⟩ := ih fun a m => h a (.tail _ m)
    exact ⟨x::xs,by simp [List.mapM_cons,hx,hs],by simp [List.mapM_cons,hy,ht]⟩

abbrev same_window := @Editor.Header.Area.bytes_eq_of_getElem?

namespace Family

/-- One observable string reads a selector word through its own pool. The function
    specifies the desired reading, including identity for a retained observation. -/
structure Demand where
  slot : Slot
  pool : Area
  change : Name → Name

def Demand.InBounds (d : Demand) (n : Nat) := d.slot.1 + d.slot.2 ≤ n ∧ d.pool.stop ≤ n

def Demand.Realized (d : Demand) (src out : ByteArray) :=
  ∃ x, readName src d.pool d.slot = some x ∧ readName out d.pool d.slot = some (d.change x)

private def ceiling (s : Slot) (ts : List Spelling.Target) := ts.foldr (fun t => min t.len) (256^s.2)
private theorem ceiling_iff : i < ceiling s ts ↔ i < 256^s.2 ∧ ∀ t ∈ ts, i < t.len := by
  induction ts with
  | nil => simp [ceiling]
  | cons t ts ih => simp only [ceiling,List.foldr_cons,Nat.lt_min,List.forall_mem_cons] at ih ⊢; grind

/-- Preserve a funded original operand when possible; each original pool supplies its own wanted spelling. -/
private def offer (size : Nat) (cell : Nat → UInt8) (write : Nat → Bool) (s : Slot) (ts : List Spelling.Target) :=
  let cap := ceiling s ts
  let idx := Word.valueAt cell s.1 s.2
  prefer cap idx fun i =>
    if i < cap then (Spelling.packet s ts i).filter (fun q => q.all (license size cell write)) else none

private theorem offer_iff : (offer size cell write s ts).allowed a ↔
    ∃ i, i < ceiling s ts ∧ Spelling.packet s ts i = some a ∧ a.all (license size cell write) := by
  unfold offer
  rw [prefer_iff]
  · simp [Option.ite_none_right_eq_some,Option.filter_eq_some_iff]
  · intro i a h; split at h <;> first | assumption | contradiction

private def subject (name : α → Option Name) (demand : α → Demand) (p : α) : Spelling.Target :=
  ⟨(demand p).pool.pos,(demand p).pool.len,(name p).map (demand p).change⟩
private def subscribers (name : α → Option Name) (demand : α → Demand) (ds : List α) (slot : Slot) :=
  (ds.filter (fun p => (demand p).slot == slot)).map (subject name demand)
private def selectors (demand : α → Demand) (ds : List α) := (ds.map (Demand.slot ∘ demand)).eraseDups

def optionsFor (size : Nat) (cell : Nat → UInt8) (name : α → Option Name) (write : Nat → Bool)
    (demand : α → Demand) (ds : List α) :=
  (selectors demand ds).map fun s => offer size cell write s (subscribers name demand ds s)

def optionsBy (size : Nat) (cell : Nat → UInt8) (name : α → Option Name)
    (l : Layout) (ds : List α) (demand : α → Demand) (w : Area) (keep : List Nat) :=
  optionsFor size cell name (writableBy l ds (Demand.slot ∘ demand) w keep) demand ds

def options (src : ByteArray) (l : Layout) (ds : List α) (demand : α → Demand) :=
  optionsBy src.size (byte src) (fun p => readName src (demand p).pool (demand p).slot) l ds demand

def Source (src : ByteArray) (l : Layout) (ds : List α) (demand : α → Demand) (w : Area) (keep : List Nat) : Prop :=
  w.stop ≤ l.pool.len ∧ Compatible (options src l ds demand w keep)

abbrev groups (src : ByteArray) (ds : List α) (demand : α → Demand) (write : Nat → Bool) :=
  optionsFor src.size (byte src) (fun p => readName src (demand p).pool (demand p).slot) write demand ds

def assign? (src : ByteArray) (ds : List α) (demand : α → Demand) (write : Nat → Bool) :=
  (fromOffers (groups src ds demand write) []).map fun q => Coordinates.emit src q.val

def realize? (src : ByteArray) (l : Layout) (ds : List α) (demand : α → Demand) (w : Area)
    (keep : List Nat) : Option ByteArray := do
  guard (w.stop ≤ l.pool.len)
  assign? src ds demand (writableBy l ds (Demand.slot ∘ demand) w keep)

/-- The same finite inverse interprets the names under any independently derived byte permissions. -/
theorem assign_of_resources (src : ByteArray) (resource : Compatible (groups src ds demand write))
    (bounds : ∀ d ∈ ds, (demand d).InBounds src.size) :
    ∃ out, assign? src ds demand write = some out ∧ out.size = src.size ∧
      (∀ i, write i = false → out[i]? = src[i]?) ∧ ∀ d ∈ ds, (demand d).Realized src out := by
  obtain ⟨picked,hq⟩ := Option.isSome_iff_exists.mp ((fromOffers_iff _ _).mpr resource)
  let q := picked.val
  obtain ⟨consistent,_,answers,origin⟩ := picked.property
  let out := Coordinates.emit src q
  have size : out.size = src.size := size_emit ..
  have licensed (d) (m : d ∈ q) : license src.size (byte src) write d := by
    obtain impossible | ⟨g,hg,a,ha,hd⟩ := origin d m
    · contradiction
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨_,_,_,ok⟩ := offer_iff.mp ha
    exact List.all_eq_true.mp ok d hd
  have sat : Satisfies q (byte out) := by
    intro d mem
    have yes := (satisfies_update_iff q (byte src)).2 consistent d mem
    rcases d with ⟨i | k,b⟩
    · have ok := licensed (.inl i,b) mem
      simp only [license,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact (byte_emit src q i ok.1).trans yes
    · exact yes
  have frame (i) (off : write i = false) : out[i]? = src[i]? := by
    by_cases hi : i < src.size
    · have eq : byte out i = byte src i := by
        by_cases hit : ∃ v, (.inl i,v) ∈ q
        · obtain ⟨v,m⟩ := hit
          have s : byte src i = v := by simpa [license,hi,off] using licensed (.inl i,v) m
          exact (sat _ m).trans s.symm
        · exact (byte_emit src q i hi).trans (unchanged q (byte src) i (by simpa using hit))
      have ho : i < out.size := size ▸ hi
      simpa [byte,hi,ho] using congrArg some eq
    · have ho : ¬i < out.size := by simpa only [size] using hi
      simp [hi,ho]
  refine ⟨out,by simp [assign?,hq,out,q],size,frame,?_⟩
  · intro p hp
    obtain ⟨word,pool⟩ := bounds p hp
    let before := fun p => readName src (demand p).pool (demand p).slot
    have key : (demand p).slot ∈ selectors demand ds := by simp [selectors,Function.comp_def]; exact ⟨p,hp,rfl⟩
    obtain ⟨a,ma,sub⟩ := answers _ (List.mem_map_of_mem key)
    obtain ⟨i,_,e,_⟩ := offer_iff.mp ma
    obtain ⟨lt,sw,rows⟩ := (Spelling.packet_iff _ _ _ (fun b => b.1.read (byte out) = b.2)).1 ⟨a,e,fun b m => sat b (sub m)⟩
    have here : subject before demand p ∈ subscribers before demand ds (demand p).slot := by
      apply List.mem_map_of_mem; simp [hp]
    obtain ⟨t,ht,st⟩ := rows _ here
    cases old : before p with
    | none => simp [subject,Spelling.Target.claim,old] at ht
    | some x =>
      have paid : Spelling.requirements (demand p).pool.pos (demand p).pool.len i ((demand p).change x) = some t := by simpa [subject,Spelling.Target.claim,old] using ht
      have spell := (Spelling.at_iff _ _ _ _ _).2 ⟨t,paid,st⟩
      have idx := (Word.requestAt_iff _ _ _ _ lt).1 sw
      have read : Spelling.readAt (demand p).slot.1 (demand p).slot.2 (demand p).pool.pos (demand p).pool.len (byte out) = some ((demand p).change x) := by
        unfold Spelling.readAt; rwa [idx]
      exact ⟨x,old,by simpa only [byte,Spelling.readAt_file _ _ _ _ _ (size ▸ word) (size ▸ pool),readName,Area.bytes,Area.stop] using read⟩

theorem from_resources (src : ByteArray) (h : Source src l ds demand w keep)
    (bounds : ∀ d ∈ ds, (demand d).InBounds src.size) :
    ∃ out, realize? src l ds demand w keep = some out ∧ out.size = src.size ∧
      (∀ i, writableBy l ds (Demand.slot ∘ demand) w keep i = false → out[i]? = src[i]?) ∧
      ∀ d ∈ ds, (demand d).Realized src out := by
  obtain ⟨out,done,more⟩ := assign_of_resources src h.2 bounds
  exact ⟨out, by simpa [realize?,guard,h.1] using done, more⟩

theorem from_layout (src : ByteArray) (h : Source src l ds demand w keep)
    (bounds : ∀ d ∈ ds, (demand d).InBounds src.size) :
    ∃ out, realize? src l ds demand w keep = some out ∧ out.size = src.size ∧
      (∀ a ∈ l.frame, a.bytes out = a.bytes src) ∧ (∀ i ∈ keep, out[i]? = src[i]?) ∧
      ∀ d ∈ ds, (demand d).Realized src out := by
  obtain ⟨out,edited,size,frame,names⟩ := from_resources src h bounds
  refine ⟨out,edited,size,?_,?_,names⟩
  · intro a mem
    apply same_window size a
    intro i lo hi
    apply frame
    have block : l.frame.any (inside · i) = true := List.any_eq_true.mpr ⟨a,mem,by simp [inside,lo,hi]⟩
    simp [writableBy,block]
  · intro i m
    exact frame i (by simp [writableBy,m])

/-- Feasibility of the finite constraints is exact for the licensed observations.
    This equivalence characterizes scope; construction needs only its source side. -/
theorem source_iff (bounds : ∀ d ∈ ds, (demand d).InBounds src.size) :
    Source src l ds demand w keep ↔ w.stop ≤ l.pool.len ∧ ∃ out : ByteArray, out.size = src.size ∧
      (∀ i, writableBy l ds (Demand.slot ∘ demand) w keep i = false → out[i]? = src[i]?) ∧
      ∀ d ∈ ds, (demand d).Realized src out := by
  constructor
  · intro possible
    obtain ⟨out,_,sz,frame,names⟩ := from_resources src possible bounds
    exact ⟨possible.1,out,sz,frame,names⟩
  · rintro ⟨room,out,sz,frame,names⟩
    refine ⟨room,byte out,by simp [Satisfies],?_⟩
    intro g hg
    obtain ⟨s,member,rfl⟩ := List.mem_map.mp hg
    let before := fun p => readName src (demand p).pool (demand p).slot
    let row := subscribers before demand ds s
    let idx := Word.valueAt (byte out) s.1 s.2
    let write := writableBy l ds (Demand.slot ∘ demand) w keep
    let P := fun (r : Probe Nat UInt8 × UInt8) => r.1.read (byte out) = r.2 ∧ license src.size (byte src) write r = true
    have paid {r : Probe Nat UInt8 × UInt8} (sat : r.1.read (byte out) = r.2)
        (bounded : ∀ i v, r = (.inl i,v) → i < src.size) : P r := by
      refine ⟨sat,?_⟩
      rcases r with ⟨i | k,b⟩
      · have lo := bounded i b rfl
        by_cases grant : write i
        · simp [license,lo,grant]
        · have same := congrArg (fun v : Option UInt8 => v.getD 0) (frame i (by simpa [write] using grant))
          simp [license,lo,grant,show byte src i = b from same.symm.trans sat]
      · simpa [license,Probe.read] using sat
    obtain ⟨p,mp,ps⟩ : ∃ p ∈ ds, (demand p).slot = s := by simpa [selectors,Function.comp_def] using member
    have sw := (Word.requestAt_iff (byte out) s.1 idx s.2 (Word.valueAt_lt ..)).2 rfl
    have words : ∀ b ∈ Word.requestAt s.1 idx s.2, P b := by
      intro b hb; apply paid (sw b hb); rintro i v rfl
      have h := Word.mem_requestAt _ _ _ hb; have ws := (bounds p mp).1; rw [ps] at ws; omega
    have term (t : Spelling.Target) (mt : t ∈ row) : idx < t.len ∧ ∃ q, t.claim idx = some q ∧ ∀ b ∈ q, P b := by
      obtain ⟨p,incl,rfl⟩ := List.mem_map.mp mt
      obtain ⟨mp,site⟩ := List.mem_filter.mp incl
      have eq : (demand p).slot = s := beq_iff_eq.mp site
      obtain ⟨x,old,fresh⟩ := names p mp
      obtain ⟨word,bound⟩ := bounds p mp
      have reading := (Spelling.readAt_file out _ _ _ _ (sz ▸ word) (sz ▸ bound)).trans fresh
      obtain ⟨q,hq,sat⟩ := (Spelling.at_iff ..).1 reading
      rw [eq] at hq
      refine ⟨(Spelling.requirements_bounds hq).1,q,?_,?_⟩
      · simp [Spelling.Target.claim,subject,before,old,idx,hq]
      · intro b hb; apply paid (sat _ hb); rintro i v rfl
        have position := (Spelling.requirements_bounds hq).2 i v hb
        simp only [Area.stop] at bound; omega
    obtain ⟨q,e,all⟩ := (Spelling.packet_iff s row idx P).2 ⟨Word.valueAt_lt ..,words,fun t m => (term t m).2⟩
    refine ⟨q,offer_iff.mpr ⟨idx,(ceiling_iff).2 ⟨Word.valueAt_lt ..,fun t m => (term t m).1⟩,e,
      List.all_eq_true.mpr (fun b hb => (all b hb).2)⟩,fun b hb => (all b hb).1⟩

theorem realizes_iff : (realize? src l ds demand w keep).isSome ↔ Source src l ds demand w keep := by
  by_cases room : w.stop ≤ l.pool.len <;>
    simp [realize?,assign?,Source,guard,room,fromOffers_iff,groups,options,optionsBy]

end Family

/-- The original single-pool interface specializes the same construction. -/
private def single (l : Layout) (sub : Name → Name) (p : Slot) : Family.Demand := ⟨p,l.pool,sub⟩

def Source (src : ByteArray) (l : Layout) (ss : List Slot) (sub : Name → Name) (w : Area) (keep : List Nat) :=
  Family.Source src l ss (single l sub) w keep

def realize? (src : ByteArray) (l : Layout) (ss : List Slot) (sub : Name → Name) (w : Area) (keep : List Nat) :=
  Family.realize? src l ss (single l sub) w keep

theorem realizes_iff : (realize? src l ss sub w keep).isSome ↔ Source src l ss sub w keep :=
  Family.realizes_iff

abbrev from_resources (src : ByteArray) (h : Source src l ss sub w keep) (bound : l.pool.stop ≤ src.size)
    (slots : ∀ p ∈ ss, p.1+p.2 ≤ src.size) :=
  Family.from_resources src h (fun p hp => ⟨slots p hp,bound⟩)

abbrev from_layout (src : ByteArray) (h : Source src l ss sub w keep) (bound : l.pool.stop ≤ src.size)
    (slots : ∀ p ∈ ss, p.1+p.2 ≤ src.size) :=
  Family.from_layout src h (fun p hp => ⟨slots p hp,bound⟩)

abbrev source_iff {l : Layout} {src : ByteArray} {ss : List Slot} {sub : Name → Name} {w : Area} {keep : List Nat}
    (bound : l.pool.stop ≤ src.size) (slots : ∀ p ∈ ss, p.1+p.2 ≤ src.size) :=
  Family.source_iff (l := l) (demand := single l sub) (w := w) (keep := keep) (fun p hp => ⟨slots p hp,bound⟩)

def edit? (src : ByteArray) (sub : Name → Name) (w : Area) (keep : List Nat := []) := do
  let l ← NeededRead.route src
  realize? src l (l.slots.map (·,8)) sub w keep

def replace? (src old newName : ByteArray) (writable : Area) (keep : List Nat := []) :=
  edit? src (fun x => if x = old then newName else x) writable keep

/-- Both ordered lists of names are freshly elected from their own bytes. -/
theorem from_source (src : ByteArray) (r : NeededRead.route src = some l)
    (h : Source src l (l.slots.map (·,8)) sub w keep) :
    ∃ out xs, edit? src sub w keep = some out ∧ out.size = src.size ∧ NeededRead.names src = some xs ∧
      NeededRead.names out = some (xs.map sub) ∧ ∀ i ∈ keep, out[i]? = src[i]? := by
  have bounds : ∀ p ∈ l.slots.map (·,8), p.1+p.2 ≤ src.size := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact NeededRead.slots_in_bounds r i hi
  obtain ⟨out,eq,size,frame,retained,atSlot⟩ := from_layout src h (NeededRead.routeWith_bounds r).1 bounds
  have routed := NeededRead.route_stable r size frame
  obtain ⟨xs,orig,fresh⟩ := mappedNames (ps := l.slots) (old := fun i => readName src l.pool (i,8))
    (new := fun i => readName out l.pool (i,8)) fun i hi => atSlot _ (List.mem_map_of_mem hi)
  refine ⟨out,xs,by simpa [edit?,r,realize?] using eq,size,?_,?_,retained⟩
  · simpa [NeededRead.names,NeededRead.namesAt,r,readName,Word.read] using orig
  · simpa [NeededRead.names,NeededRead.namesAt,routed,readName,Word.read] using fresh

end ElfTheory.NeededPool
