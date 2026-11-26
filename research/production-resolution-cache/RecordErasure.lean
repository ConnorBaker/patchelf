import OccurrenceErase
open NoteProjection (scanWith)

namespace RecordErasure
open Editor.Header Editor.ResolutionNote

private theorem word_in (p b t : ByteArray) (f : Format) (i w : Nat) (fits : i+w ≤ b.size) :
    f.read (p ++ (b++t)) (p.size+i) w = f.read b i w := by
  have bound : p.size+i+w ≤ (p ++ (b++t)).size := by simp; omega
  simp only [Format.read,word,Nat.not_lt_of_ge bound,Nat.not_lt_of_ge fits,ite_false,
    Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply List.forIn'_congr rfl rfl
  intro n hn acc
  have inRange : n < w := by simpa [Std.Legacy.Range.size] using hn
  have j : (if f.big then n else w-1-n) < w := by split <;> omega
  have ib : i+(if f.big then n else w-1-n) < b.size := by omega
  have pb : p.size+i+(if f.big then n else w-1-n) < (p++(b++t)).size := by simp; omega
  dsimp only
  rw [getElem!_pos b _ ib,getElem!_pos (p++(b++t)) _ pb]
  rw [ByteArray.getElem_append_right (by omega)]
  simp only [Nat.add_assoc,Nat.add_sub_cancel_left,ByteArray.getElem_append_left ib]


private theorem slice_in (p b t : ByteArray) (i j : Nat) (endFits : j ≤ b.size) :
    (p ++ (b++t)).extract (p.size+i) (p.size+j) = b.extract i j := by
  rw [ByteArray.extract_append_size_add,ByteArray.extract_append]
  have small : t.extract (i-b.size) 0 = .empty := by simp
  simp [Nat.sub_eq_zero_of_le endFits,small]

private abbrev Cursor (α : Type) := Nat × List α
private def advance (f : Format) (b : ByteArray) (a : Nat) (project : Area → Area → α) (s : Cursor α) : ForInStep (Cursor α) :=
  let (i,rs) := s
  if i+12>b.size then .done s else
    let n := (f.read b i 4).toOption.getD 0
    let d := (f.read b (i+4) 4).toOption.getD 0
    let start := i+aligned (12+n) a
    if start+d>b.size then .done s else
      let found := (f.read b (i+8) 4).toOption == some noteType && b.extract (i+12) (i+12+n) == owner
      let width := aligned (start-i+d) a
      if found then .yield (i+width,project ⟨i,width⟩ ⟨start,d⟩::rs) else .yield (i+width,rs)

private def walk (k : β → ForInStep β) : Nat → β → β
  | 0,s => s
  | fuel+1,s => match k s with | .done t => t | .yield t => walk k fuel t

private theorem list_walk (l : List Nat) (k : β → ForInStep β) (s : β) :
    forIn (m:=Id) l s (fun _ s => k s) = walk k l.length s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.forIn_cons,List.length_cons,walk,bind]
    cases k s <;> first | rfl | apply ih

private theorem scan_walk (f : Format) (b : ByteArray) (a : Nat) (proj : Area → Area → α) (ok : a &&& (a-1) = 0) (lo : 4 ≤ a) :
    scanWith f b a proj = let result := walk (advance f b a proj) (b.size/12) (0,[])
                          (result.2.reverse,result.1) := by
  unfold scanWith
  simp only [Nat.max_eq_right lo,ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Bool.false_or]
  change (let result := forIn (m:=Id) (List.range' 0 (b.size/12)) (0,[]) (fun _ s => advance f b a proj s)
          (result.2.reverse,result.1)) = _
  rw [list_walk]
  simp

def wordAt (f : Format) (b : ByteArray) (i : Nat) := (f.read b i 4).toOption.getD 0
def payloadAt (f : Format) (b : ByteArray) (a : Nat) := aligned (12+wordAt f b 0) a

structure Frame (f : Format) (a : Nat) where
  raw : ByteArray
  header : 12 ≤ raw.size
  ownerFits : 12+wordAt f raw 0 ≤ raw.size
  descriptorFits : payloadAt f raw a+wordAt f raw 4 ≤ raw.size
  padded : aligned (payloadAt f raw a+wordAt f raw 4) a = raw.size

def Frame.selected (r : Frame f a) : Bool :=
  (f.read r.raw 8 4).toOption == some noteType && r.raw.extract 12 (12+wordAt f r.raw 0) == owner

def Frame.observe (r : Frame f a) (base : Nat) (project : Area → Area → α) : Option α :=
  if r.selected then some (project ⟨base,r.raw.size⟩ ⟨base+payloadAt f r.raw a,wordAt f r.raw 4⟩) else none

def Frame.descriptor (r : Frame f a) := r.observe 0 fun _ d => d.bytes r.raw

private theorem advance_frame (r : Frame f a) (p t : ByteArray) (proj : Area → Area → α) (rs : List α) :
    advance f (p++(r.raw++t)) a proj (p.size,rs) =
      .yield (p.size+r.raw.size,(r.observe p.size proj).toList ++ rs) := by
  have h := r.header
  have nw := word_in p r.raw t f 0 4 (by omega)
  have dw := word_in p r.raw t f 4 4 (by omega)
  have tw := word_in p r.raw t f 8 4 (by omega)
  have own := slice_in p r.raw t 12 (12+wordAt f r.raw 0) r.ownerFits
  have room : p.size+12 ≤ (p++(r.raw++t)).size := by simp; omega
  have room' : p.size+(payloadAt f r.raw a+wordAt f r.raw 4) ≤ (p++(r.raw++t)).size := by
    have hd := r.descriptorFits; simp; omega
  simp only [Nat.add_zero] at nw
  have pad := r.padded
  simp only [payloadAt,wordAt] at own pad room'
  simp only [advance,Frame.observe,Frame.selected,payloadAt,wordAt,Nat.not_lt_of_ge room,ite_false,nw,dw,tw,Nat.add_assoc,
    Nat.not_lt_of_ge room',Nat.add_sub_cancel_left,pad,own]
  split <;> rename_i hf <;> simp [hf]

def bytes (rs : List (Frame f a)) := rs.foldr (fun r tail => r.raw ++ tail) ByteArray.empty

def readings (proj : Area → Area → α) : List (Frame f a) → Nat → List α
  | [],_ => []
  | r :: rs,p => (r.observe p proj).toList ++ readings proj rs (p+r.raw.size)

private theorem walk_frames (rs : List (Frame f a)) (p : ByteArray) (proj : Area → Area → α) (acc : List α) (fuel : Nat)
    (enough : rs.length ≤ fuel) :
    walk (advance f (p++bytes rs) a proj) fuel (p.size,acc) =
      ((p++bytes rs).size,(readings proj rs p.size).reverse ++ acc) := by
  induction rs generalizing p acc fuel with
  | nil =>
    cases fuel <;> simp [bytes,readings,walk,advance]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have next := ih (p++r.raw) ((r.observe p.size proj).toList ++ acc) n (by simpa using enough)
      simp only [bytes,List.foldr_cons] at *
      rw [walk,advance_frame]
      rw [← ByteArray.append_assoc]
      simp only [ByteArray.size_append] at next
      simp only []
      rw [next]
      cases h : r.observe p.size proj <;> simp [h,readings,List.append_assoc]

private theorem fuel_bound (rs : List (Frame f a)) : rs.length*12 ≤ (bytes rs).size := by
  induction rs with
  | nil => simp [bytes]
  | cons r tail ih =>
    change (tail.length+1)*12 ≤ (r.raw++bytes tail).size
    have h := r.header
    simp; omega

theorem project_frames (rs : List (Frame f a)) (proj : Area → Area → α) (power : a &&& (a-1) = 0) (lo : 4 ≤ a) :
    scanWith f (bytes rs) a proj = (readings proj rs 0,(bytes rs).size) := by
  rw [scan_walk f _ _ _ power lo]
  have all := walk_frames rs .empty proj [] ((bytes rs).size/12) ((Nat.le_div_iff_mul_le (by decide)).2 (fuel_bound rs))
  simp only [ByteArray.empty_append,ByteArray.size_empty,List.append_nil] at all
  simp [all]

private theorem read_bytes (rs : List (Frame f a)) (p : ByteArray) :
    readings (fun _ d => d.bytes (p++bytes rs)) rs p.size = rs.filterMap Frame.descriptor := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (p++r.raw)
    rw [readings]
    change ((r.observe p.size (fun _ d => d.bytes (p++(r.raw++bytes rs)))).toList ++
      readings (fun _ d => d.bytes (p++(r.raw++bytes rs))) rs (p.size+r.raw.size)) = _
    rw [← ByteArray.append_assoc,← ByteArray.size_append,tail,ByteArray.append_assoc]
    simp only [Frame.observe,Frame.descriptor,Area.bytes,Area.stop,Nat.zero_add,Nat.add_assoc,
      slice_in p r.raw (bytes rs) _ _ r.descriptorFits,List.filterMap_cons]
    split <;> rfl

theorem scan_frames (rs : List (Frame f a)) (power : a &&& (a-1) = 0) (lo : 4 ≤ a) :
    scan f (bytes rs) a = (rs.filterMap Frame.descriptor,(bytes rs).size) := by
  rw [NoteProjection.scan_eq,project_frames _ _ power lo]
  have same := read_bytes rs .empty
  simpa using same

/-- Dropping the selected occurrence leaves the two original ordered sequences
    and the exact foreign record bytes, including their padding. -/
theorem erase_one (pre post : List (Frame f a)) (selected : Frame f a)
    (power : a &&& (a-1) = 0) (lo : 4 ≤ a) :
    scan f (bytes (pre ++ selected :: post)) a =
      (pre.filterMap Frame.descriptor ++ selected.descriptor.toList ++ post.filterMap Frame.descriptor,
       (bytes (pre ++ selected :: post)).size) ∧
    scan f (bytes (pre ++ post)) a =
      (pre.filterMap Frame.descriptor ++ post.filterMap Frame.descriptor,(bytes (pre ++ post)).size) := by
  rw [scan_frames _ power lo,scan_frames _ power lo]
  cases h : selected.descriptor <;> simp [h,List.append_assoc]

private def frame? (f : Format) (a : Nat) (b : ByteArray) : Option (Frame f a) :=
  if h : 12 ≤ b.size ∧ 12+wordAt f b 0 ≤ b.size ∧ payloadAt f b a+wordAt f b 4 ≤ b.size ∧
      aligned (payloadAt f b a + wordAt f b 4) a = b.size then
    some ⟨b,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

private def partitionN (f : Format) (a : Nat) : Nat → (b : ByteArray) → Option {rs : List (Frame f a) // bytes rs = b}
  | n,b => if empty : b = .empty then some ⟨[],empty.symm⟩ else match n with
    | 0 => none
    | fuel+1 => do
      let k := aligned (payloadAt f b a + wordAt f b 4) a
      let front := b.extract 0 k
      let tail := b.extract k b.size
      let ⟨r,hr⟩ ← (frame? f a front).attach
      let ⟨rs,rest⟩ ← partitionN f a fuel tail
      have first : r.raw = front := by
        unfold frame? at hr; split at hr <;> simp_all <;> subst r <;> rfl
      return ⟨r::rs,by
        change r.raw ++ bytes rs = b
        rw [first,rest]; simp [front,tail,ByteArray.extract_append_extract]⟩

/-- Source-only acquisition reads each original record's header, descriptor
    and full declared padding. A successful decomposition covers every byte. -/
def partition (f : Format) (a : Nat) (b : ByteArray) := partitionN f a (b.size/12) b

theorem bytes_append (xs ys : List (Frame f a)) : bytes (xs++ys) = bytes xs ++ bytes ys := by
  induction xs with
  | nil => simp [bytes]
  | cons x xs ih => simpa [bytes,ByteArray.append_assoc] using congrArg (x.raw ++ ·) ih

private theorem skip (pre post : List (Frame f a)) (proj : Area → Area → α) (base : Nat)
    (foreign : ∀ r ∈ pre, r.selected = false) :
    readings proj (pre++post) base = readings proj post (base+(bytes pre).size) := by
  induction pre generalizing base with
  | nil => simp [bytes]
  | cons r pre ih =>
    simp [readings,Frame.observe,foreign r (by simp),ih (base+r.raw.size) (fun x h => foreign x (by simp [h])),
      bytes,Nat.add_assoc]

private theorem no_hits (post : List (Frame f a)) (proj : Area → Area → α) (base : Nat)
    (foreign : ∀ r ∈ post, r.selected = false) : readings proj post base = [] := by
  simpa only [List.append_nil,readings] using skip post [] proj base foreign

/-- The ordinary eraser elects the actual aligned frame, at any position among
    foreign records. It copies all other bytes and their runtime scan reaches EOF. -/
theorem actual (pre post : List (Frame f a)) (r : Frame f a) (power : a &&& (a-1) = 0) (lo : 4 ≤ a)
    (before : ∀ s ∈ pre, s.selected = false) (after : ∀ s ∈ post, s.selected = false)
    (selected : r.descriptor = some d) :
    OccurrenceErase.remove f (bytes (pre++r::post)) a d = some (some (bytes (pre++post))) ∧
    scan f (bytes (pre++post)) a = ([],(bytes (pre++post)).size) := by
  let src := bytes (pre++r::post)
  let base := (bytes pre).size
  have source : src = bytes pre ++ (r.raw ++ bytes post) := bytes_append _ _
  let pr := fun (frame desc : Area) => (frame,desc.bytes src)
  have yes : r.selected = true := by
    cases hn : r.selected <;> try rfl
    simp [Frame.descriptor,Frame.observe,hn] at selected
  have descValue : r.raw.extract (payloadAt f r.raw a) (payloadAt f r.raw a+wordAt f r.raw 4) = d := by
    simpa [Frame.descriptor,Frame.observe,yes,Area.bytes,Area.stop] using selected
  have atSite : r.observe base pr = some (⟨base,r.raw.size⟩,d) := by
    simp only [Frame.observe,yes,ite_true,pr,Area.bytes,Area.stop,base,Nat.add_assoc,source,
      slice_in _ _ _ _ _ r.descriptorFits,descValue]
  have hits := project_frames (pre++r::post) pr power lo
  rw [skip pre _ _ _ before] at hits
  simp only [Nat.zero_add,readings,show (bytes pre).size = base from rfl,atSite,no_hits post _ _ after] at hits
  have range : base+r.raw.size ≤ src.size := by simp [base,source]
  have identified : OccurrenceErase.frame? f src a d = some (some ⟨base,r.raw.size⟩) := by
    unfold OccurrenceErase.frame?
    change (match (scanWith f src a pr).1 with | [] => _ | [(_, _)] => _ | _ => _) = _
    rw [hits]
    simp [guard,Area.stop,range]
  have erased := OccurrenceErase.remove_at identified
  have sliced : src.extract 0 base ++ src.extract (base+r.raw.size) src.size = bytes (pre++post) := by
    have left : src.extract 0 base = bytes pre := by rw [source,ByteArray.extract_append_eq_left rfl]
    have right : src.extract (base+r.raw.size) src.size = bytes post := by
      rw [source,← ByteArray.append_assoc]
      apply ByteArray.extract_append_eq_right <;> simp [base]
    rw [left,right,bytes_append]
  constructor
  · simpa [Area.stop,sliced] using erased
  · rw [NoteProjection.scan_eq,project_frames _ _ power lo]
    have none := no_hits (pre++post) (fun _ a => a.bytes (bytes (pre++post))) 0
      (fun s h => (List.mem_append.mp h).elim (before s) (after s))
    rw [none]

/-- The original reader supplies the selected occurrence; complete acquisition
    needs no caller-supplied index, expected residual or reads of a new file. -/
theorem from_original (acquired : (partition f a src).isSome) (power : a &&& (a-1) = 0)
    (lo : 4 ≤ a) (unique : (scan f src a).1 = [d]) :
    let rs := ((partition f a src).get acquired).1
    let retained := bytes (rs.filter fun r => !r.selected)
    OccurrenceErase.remove f src a d = some (some retained) ∧ scan f retained a = ([],retained.size) := by
  let ticket := (partition f a src).get acquired
  change OccurrenceErase.remove f src a d = some (some (bytes (ticket.1.filter _))) ∧ _
  rw [← ticket.property,scan_frames _ power lo] at unique
  obtain ⟨pre,r,post,split,before,selected,empty⟩ := List.filterMap_eq_cons_iff.mp unique
  have foreign (s : Frame f a) (h : s.descriptor = none) : s.selected = false := by
    cases v : s.selected <;> simp_all [Frame.descriptor,Frame.observe]
  have left s h := foreign s (before s h)
  have right s h := foreign s (List.filterMap_eq_nil_iff.mp empty s h)
  have take : r.selected = true := by cases v : r.selected <;> simp_all [Frame.descriptor,Frame.observe]
  have preKept : pre.filter (fun x => !x.selected) = pre := List.filter_eq_self.mpr (fun x h => by simp [left x h])
  have postKept : post.filter (fun x => !x.selected) = post := List.filter_eq_self.mpr (fun x h => by simp [right x h])
  have srcEq := ticket.property.symm.trans (congrArg bytes split)
  have kept : ticket.1.filter (fun x => !x.selected) = pre++post := by simp [split,take,preKept,postKept]
  change _ ∧ scan f (bytes (ticket.1.filter _)) a = ([],(bytes (ticket.1.filter _)).size)
  rw [kept,srcEq]
  exact actual pre post r power lo left right selected

private def foreign (f : Format) : ByteArray :=
  f.encode 4 4 ++ f.encode 8 4 ++ f.encode 3 4 ++ ⟨#[71,78,85,0,1,2,3,4,5,6,7,8]⟩
private def d : ByteArray := ⟨#[65,0,0]⟩
private def cache8 (f : Format) : ByteArray :=
  f.encode 6 4 ++ f.encode 3 4 ++ f.encode noteType 4 ++ owner ++
    ⟨#[41,42,43,44,45,46]⟩ ++ d ++ ⟨#[31,32,33,34,35]⟩

/-- Nonzero foreign padding and truncated final padding have different meanings.
    The scanner may recognize a descriptor for which the eraser lacks a whole frame. -/
example (f : Format) :
    let c := encode f d
    let cut := c.extract 0 23
    scan f cut 4 = ([d],24) ∧ (partition f 4 cut).isNone ∧ OccurrenceErase.remove f cut 4 d = none ∧
    (partition f 4 (c.push 7)).isNone ∧ OccurrenceErase.remove f (c.push 7) 4 d = some (some ⟨#[7]⟩) := by
  obtain ⟨w,e⟩ := f
  cases w <;> cases e <;> decide +kernel

example (f : Format) :
    let g := foreign f
    let c := encode f d
    let wide := cache8 f
    (partition f 4 (c++g)).isSome ∧ OccurrenceErase.remove f (c++g) 4 d = some (some g) ∧
    (partition f 4 (g++c++g)).isSome ∧ OccurrenceErase.remove f (g++c++g) 4 d = some (some (g++g)) ∧
    (partition f 4 (g++c)).isSome ∧ OccurrenceErase.remove f (g++c) 4 d = some (some g) ∧
    (partition f 8 (g++wide++g)).isSome ∧ OccurrenceErase.remove f (g++wide++g) 8 d = some (some (g++g)) ∧
    OccurrenceErase.remove f (c++c) 4 d = none := by
  obtain ⟨w,e⟩ := f
  cases w <;> cases e <;> decide +kernel

end RecordErasure
