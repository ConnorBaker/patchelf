import ElfTheory.NeededRead
import ElfTheory.Dependent
import ElfTheory.Spelling
import ElfTheory.Emit

namespace ElfTheory.NeededPool
open Coordinates Dependent Editor.Header

abbrev Bytes := Request Nat UInt8
abbrev Choices := List Bytes
abbrev Slot := Nat × Nat

/-- Try one finite conjunction per reader, checking shared bytes before visiting
    the next reader. The full product of alternatives need never be allocated. -/
private def visit : List Choices → Bytes → Option Bytes
  | [], q => if Consistent q then some q else none
  | g :: gs, q => g.findSome? fun a => if Consistent (a ++ q) then visit gs (a ++ q) else none

/-- An independently impossible reading rules out the entire conjunction. -/
def select? (gs : List Choices) (q : Bytes) :=
  if [] ∈ gs then none else visit gs q

/-- A common finite resource on the original coordinates for every reading.
    Neither an emitted file nor nominated string offsets are inputs. -/
def Compatible (gs : List Choices) (q : Bytes := []) : Prop :=
  ∃ ds : Bytes, Consistent ds ∧ q ⊆ ds ∧ ∀ g ∈ gs, ∃ a ∈ g, a ⊆ ds

private theorem checked {q ds : Bytes} (sub : q ⊆ ds) (ok : Consistent ds) : Consistent q :=
  consistent_of_satisfies (file := update ds (fun _ => 0)) fun d h => (satisfies_update_iff ..).2 ok d (sub h)

theorem choose_of_compatible (h : Compatible gs q) : ∃ r, select? gs q = some r := by
  have nonempty : [] ∉ gs := fun bad => by obtain ⟨_,_,_,all⟩ := h; simpa using all [] bad
  rw [select?,ite_eq_right nonempty]
  clear nonempty
  obtain ⟨ds,ok,incl,all⟩ := h
  induction gs generalizing q with
  | nil => exact ⟨q,by simp [visit,checked incl ok]⟩
  | cons g gs ih =>
    obtain ⟨a,mem,sub⟩ := all g (.head _)
    have next : a ++ q ⊆ ds := List.append_subset.mpr ⟨sub,incl⟩
    obtain ⟨r,hr⟩ := ih next (fun k mk => all k (.tail _ mk))
    apply Option.isSome_iff_exists.mp
    simp only [visit,List.findSome?_isSome_iff]
    exact ⟨a,mem,by simp [checked next ok,hr]⟩

private theorem compatible_of_model (hs : Satisfies q f) (all : ∀ g ∈ gs, Models g f) : Compatible gs q := by
  induction gs generalizing q with
  | nil => exact ⟨q,consistent_of_satisfies hs,List.Subset.refl _,by simp⟩
  | cons g gs ih =>
    obtain ⟨a,mem,sa⟩ := all g (.head _)
    have sat : Satisfies (a ++ q) f := fun d hd => (List.mem_append.mp hd).elim (sa d) (hs d)
    obtain ⟨ds,ok,inc,rest⟩ := ih sat (fun k h => all k (.tail _ h))
    obtain ⟨ha,hq⟩ := List.append_subset.mp inc
    refine ⟨_,ok,hq,?_⟩
    intro k h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a,mem,ha⟩
    · exact rest k h

private theorem selected {gs : List Choices} {q r : Bytes} (h : select? gs q = some r) :
    Consistent r ∧ q ⊆ r ∧ (∀ g ∈ gs, ∃ a ∈ g, a ⊆ r) ∧
      (∀ d ∈ r, d ∈ q ∨ ∃ g ∈ gs, ∃ a ∈ g, d ∈ a) := by
  unfold select? at h
  split at h <;> try contradiction
  rename_i possible
  clear possible
  induction gs generalizing q with
  | nil =>
    simp only [visit] at h
    split at h <;> simp_all
  | cons g gs ih =>
    obtain ⟨a,ha,found⟩ := List.exists_of_findSome?_eq_some h
    split at found <;> try contradiction
    obtain ⟨ok,sub,groups,source⟩ := ih found
    have both := List.append_subset.mp sub
    refine ⟨ok,both.2,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨a,ha,both.1⟩
      · exact groups k hk
    · intro d hd
      rcases source d hd with h | ⟨k,hk,x,hx,mem⟩
      · rcases List.mem_append.mp h with h | h
        · exact .inr ⟨_,.head _,_,ha,h⟩
        · exact .inl h
      · exact .inr ⟨_,.tail _ hk,_,hx,mem⟩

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

private def ranked (size : Nat) (cell : Nat → UInt8) (write : Nat → Bool) (gs : Choices) : Choices :=
  let valid := gs.filter fun q => q.all (license size cell write)
  let (old,others) := valid.partition fun q => q.all fun (p,v) => p.read cell == v
  old ++ others

private theorem rank_mem : a ∈ ranked size cell write gs ↔ a ∈ gs ∧ a.all (license size cell write) := by
  unfold ranked
  rw [List.mem_append,← List.mem_partition,List.mem_filter]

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

private abbrev Demand.inverse (d : Demand) :=
  Spelling.inverseAt d.slot.1 d.slot.2 d.pool.pos d.pool.len

/-- Alternatives are inverse images of each requested name: a word value and the
    bytes at the location it elects in the same candidate. -/
def optionsFor (size : Nat) (cell : Nat → UInt8) (name : α → Option Name)
    (write : Nat → Bool) (demand : α → Demand) (d : α) : Choices :=
  match name d with
  | none => []
  | some x => ranked size cell write ((demand d).inverse.compile ((demand d).change x))

def optionsBy (size : Nat) (cell : Nat → UInt8) (name : α → Option Name)
    (l : Layout) (ds : List α) (demand : α → Demand) (w : Area) (keep : List Nat) :=
  optionsFor size cell name (writableBy l ds (Demand.slot ∘ demand) w keep) demand

def options (src : ByteArray) (l : Layout) (ds : List α) (demand : α → Demand) :=
  optionsBy src.size (byte src) (fun d => readName src (demand d).pool (demand d).slot) l ds demand

def Source (src : ByteArray) (l : Layout) (ds : List α) (demand : α → Demand) (w : Area) (keep : List Nat) : Prop :=
  w.stop ≤ l.pool.len ∧ Compatible (ds.map (options src l ds demand w keep))

abbrev groups (src : ByteArray) (ds : List α) (demand : α → Demand) (write : Nat → Bool) :=
  ds.map (optionsFor src.size (byte src) (fun d => readName src (demand d).pool (demand d).slot) write demand)

def assign? (src : ByteArray) (ds : List α) (demand : α → Demand) (write : Nat → Bool) :=
  (select? (groups src ds demand write) []).map (Coordinates.emit src)

def realize? (src : ByteArray) (l : Layout) (ds : List α) (demand : α → Demand) (w : Area)
    (keep : List Nat) : Option ByteArray := do
  guard (w.stop ≤ l.pool.len)
  assign? src ds demand (writableBy l ds (Demand.slot ∘ demand) w keep)

private theorem option_mem (h : a ∈ optionsFor src.size (byte src)
    (fun d => readName src (demand d).pool (demand d).slot) write demand d) :
    ∃ x, readName src (demand d).pool (demand d).slot = some x ∧
      a ∈ (demand d).inverse.compile ((demand d).change x) ∧ a.all (license src.size (byte src) write) := by
  unfold optionsFor at h
  split at h <;> simp_all [rank_mem]

/-- The same finite inverse interprets the names under any independently derived byte permissions. -/
theorem assign_of_resources (src : ByteArray) (resource : Compatible (groups src ds demand write))
    (bounds : ∀ d ∈ ds, (demand d).InBounds src.size) :
    ∃ out, assign? src ds demand write = some out ∧ out.size = src.size ∧
      (∀ i, write i = false → out[i]? = src[i]?) ∧ ∀ d ∈ ds, (demand d).Realized src out := by
  obtain ⟨q,hq⟩ := choose_of_compatible resource
  obtain ⟨consistent,_,answers,origin⟩ := selected hq
  let out := Coordinates.emit src q
  have size : out.size = src.size := size_emit ..
  have licensed (d) (m : d ∈ q) : license src.size (byte src) write d := by
    obtain impossible | ⟨g,hg,a,ha,hd⟩ := origin d m
    · contradiction
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨_,_,_,ok⟩ := option_mem ha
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
  refine ⟨out,by simp [assign?,hq,out],size,frame,?_⟩
  · intro p hp
    obtain ⟨word,pool⟩ := bounds p hp
    obtain ⟨a,m,inq⟩ := answers _ (List.mem_map_of_mem hp)
    obtain ⟨x,before,alt,_⟩ := option_mem m
    have read := ((demand p).inverse.exact_iff (byte out) ((demand p).change x)).mp
      ⟨a,alt,fun d hd => sat d (inq hd)⟩
    refine ⟨x,before,?_⟩
    simpa only [byte, Spelling.readAt_file _ _ _ _ _ (size ▸ word) (size ▸ pool), readName,Area.bytes,Area.stop] using read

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
    refine ⟨room,compatible_of_model (f := byte out) (by simp [Satisfies]) ?_⟩
    intro g hg
    obtain ⟨p,member,rfl⟩ := List.mem_map.mp hg
    obtain ⟨x,before,after⟩ := names p member
    obtain ⟨word,bound⟩ := bounds p member
    let d := demand p
    have reading := (Spelling.readAt_file out d.slot.1 d.slot.2 d.pool.pos d.pool.len (sz ▸ word) (sz ▸ bound)).trans after
    obtain ⟨a,mem,sat⟩ := ((Spelling.inverseAt ..).exact_iff (byte out) ((demand p).change x)).mpr reading
    refine ⟨a,?_,sat⟩
    rw [options,optionsBy,optionsFor,before]
    apply rank_mem.mpr
    refine ⟨mem,List.all_eq_true.mpr ?_⟩
    rintro ⟨i | k,b⟩ hd
    · have limits := Spelling.mem_bounds mem hd
      have lo : i < src.size := by dsimp only [d] at limits; simp only [Area.stop] at bound; omega
      by_cases grant : writableBy l ds (Demand.slot ∘ demand) w keep i
      · simp [license,lo,grant]
      · have same := congrArg (fun v : Option UInt8 => v.getD 0) (frame i (by simpa using grant))
        have value : byte out i = b := sat _ hd
        simp [license,lo,grant,show byte src i = b from same.symm.trans value]
    · simpa [license,Probe.read] using sat _ hd

theorem realizes_iff : (realize? src l ds demand w keep).isSome ↔ Source src l ds demand w keep := by
  unfold realize? assign? Source
  change (do guard (w.stop ≤ l.pool.len); (select? (ds.map (options src l ds demand w keep)) []).map (Coordinates.emit src)).isSome ↔ _
  by_cases room : w.stop ≤ l.pool.len
  · simp [guard,room]
    constructor
    · intro present
      obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨c,inc,groups,_⟩ := selected hq
      exact ⟨q,c,inc,groups⟩
    · intro h
      obtain ⟨q,hq⟩ := choose_of_compatible h
      simp [hq]
  · simp [guard,room]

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
