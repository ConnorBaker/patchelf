import Editor.ResolutionView
namespace FrameStream
open Editor.Header Editor.ResolutionNote

structure Shape where
  width : Nat
  data : Area
  ownerStop : Nat
  cacheType : Bool

def shape (f : Format) (a : Nat) (h : ByteArray) : Shape :=
  let n := (f.read h 0 4).toOption.getD 0
  let d := (f.read h 4 4).toOption.getD 0
  let pos := aligned (12+n) a
  ⟨aligned (pos+d) a,⟨pos,d⟩,12+n,(f.read h 8 4).toOption == some noteType⟩

structure Record where
  raw : ByteArray
  shape : Shape

def Record.selected (r : Record) := r.shape.cacheType && r.raw.extract 12 r.shape.ownerStop == owner

/-- Only descriptor bounds stop a legacy read. The aligned width can cross
    EOF while the available raw bytes still supply the complete descriptor. -/
def one (f : Format) (b : ByteArray) (a pos : Nat) : Option Record := do
  guard (pos+12 ≤ b.size)
  let s := shape f a (b.extract pos (pos+12))
  guard (pos+s.data.stop ≤ b.size)
  return ⟨b.extract pos (pos+s.width),s⟩

structure Stream where
  rows : List Record
  cursor : Nat
  tail : ByteArray

def parse (f : Format) (b : ByteArray) (a : Nat) (named : Bool) : Nat → Nat → Stream
  | 0,p => ⟨[],p,b.extract p b.size⟩
  | n+1,p => match one f b a p with
    | none => ⟨[],p,b.extract p b.size⟩
    | some r =>
      let q := p+r.shape.width
      let rest := if named then (⟨[],q,b.extract q b.size⟩ : Stream) else parse f b a named n q
      {rest with rows := r::rest.rows}

def decode (f : Format) (b : ByteArray) (alignment : Nat) (named := false) : Stream :=
  let a := max 4 alignment
  if a &&& (a-1) != 0 then ⟨[],0,b⟩ else parse f b a named (b.size/12) 0

def scan (f : Format) (b : ByteArray) (a : Nat) (named := false) :=
  let s := decode f b a named
  ((s.rows.filter (fun r => named || r.selected)).map (fun r => r.shape.data.bytes r.raw),s.cursor)

def join (rows : List Record) (tail := ByteArray.empty) := rows.foldr (fun r b => r.raw ++ b) tail

def Stream.erase (s : Stream) (d : ByteArray) (named := false) : Option (Option ByteArray) :=
  let hit := fun (r : Record) => named || r.selected
  match s.rows.filter hit with
  | [] => some none
  | [r] => do
    guard (r.shape.data.bytes r.raw == d && r.shape.width ≤ r.raw.size)
    return some (join (s.rows.filter (fun x => !hit x)) s.tail)
  | _ => none

def erase (f : Format) (b : ByteArray) (a : Nat) (d : ByteArray) (named := false) :=
  (decode f b a named).erase d named

/-- Independently read conditions on a single original frame. -/
def Complete (f : Format) (a : Nat) (r : Record) : Prop :=
  12 ≤ r.raw.size ∧ shape f a (r.raw.extract 0 12) = r.shape ∧
    r.shape.data.stop ≤ r.raw.size ∧ r.shape.width = r.raw.size

private theorem slice (p b t : ByteArray) (i j : Nat) (fits : j ≤ b.size) :
    (p++(b++t)).extract (p.size+i) (p.size+j) = b.extract i j := by
  rw [ByteArray.extract_append_size_add,ByteArray.extract_append]
  have empty : t.extract (i-b.size) 0 = .empty := by simp
  simp [Nat.sub_eq_zero_of_le fits,empty]

private theorem one_join (r : Record) (p t : ByteArray) (c : Complete f a r) :
    one f (p++(r.raw++t)) a p.size = some r := by
  obtain ⟨head,parsed,data,width⟩ := c
  have header := slice p r.raw t 0 12 head
  have full := slice p r.raw t 0 r.raw.size (Nat.le_refl _)
  have enough : 12 ≤ r.raw.size+t.size := by omega
  have body : r.shape.data.stop ≤ r.raw.size+t.size := by omega
  simp only [Nat.add_zero,ByteArray.extract_zero_size] at header full
  simp [one,enough,header,parsed,body,width,full,guard]

private theorem parse_join (rs : List Record) (p : ByteArray) (n : Nat)
    (valid : ∀ r ∈ rs, Complete f a r) (fuel : rs.length ≤ n) :
    parse f (p++join rs) a false n p.size = ⟨rs,(p++join rs).size,.empty⟩ := by
  induction rs generalizing p n with
  | nil =>
    have stop : ¬ p.size+12 ≤ p.size := by omega
    cases n <;> simp [join,parse,one,guard,stop] <;> rfl
  | cons r rs ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have c := valid r (by simp)
      have next := ih (p++r.raw) n (fun x hx => valid x (by simp [hx])) (by simpa using fuel)
      change parse f (p++(r.raw++join rs)) a false (n+1) p.size = _
      rw [parse,one_join _ _ _ c]
      simp only [Bool.false_eq_true,ite_false,c.2.2.2,← ByteArray.size_append,← ByteArray.append_assoc,next]
      simp [join,ByteArray.append_assoc]

theorem decode_join (rs : List Record) (valid : ∀ r ∈ rs, Complete f a r)
    (power : a &&& (a-1) = 0) (lo : 4 ≤ a) :
    decode f (join rs) a = ⟨rs,(join rs).size,.empty⟩ := by
  have bound : rs.length*12 ≤ (join rs).size := by
    induction rs with
    | nil => simp [join]
    | cons r rs ih =>
      have h := (valid r (by simp)).1
      have tail := ih (fun x hx => valid x (by simp [hx]))
      change (rs.length+1)*12 ≤ (r.raw++join rs).size
      simp; omega
  simpa [decode,Nat.max_eq_right lo,power] using parse_join rs .empty ((join rs).size/12) valid
    ((Nat.le_div_iff_mul_le (by decide)).2 bound)

/-- Filtering the actual parse is the eraser. Rereading the retained bytes
    follows from complete original frames. The caller need not choose an index. -/
theorem erase_complete (s : decode f b a = original) (valid : ∀ r ∈ original.rows, Complete f a r)
    (tail : original.tail = .empty) (power : a &&& (a-1) = 0) (lo : 4 ≤ a) (unique : (scan f b a).1 = [d]) :
    let kept := original.rows.filter (fun r => !r.selected)
    erase f b a d = some (some (join kept)) ∧ scan f (join kept) a = ([],(join kept).size) := by
  simp only [scan,s,Bool.false_or] at unique
  obtain ⟨r,hit,data⟩ := List.map_eq_singleton_iff.mp unique
  have mem : r ∈ original.rows := (List.mem_filter.mp (by rw [hit]; simp)).1
  have c := valid r mem
  have retained r (h : r ∈ original.rows.filter (fun x => !x.selected)) := valid r (List.mem_filter.mp h).1
  simp [erase,Stream.erase,s,hit,data,tail,c.2.2.2,guard,scan,decode_join _ retained power lo]

private theorem aligned_ge (n a : Nat) (positive : 0 < a) : n ≤ aligned n a := by
  have h := Nat.div_add_mod (n+a-1) a
  have m := Nat.mod_lt (n+a-1) positive
  unfold aligned
  rw [Nat.mul_comm]
  omega

private theorem one_complete (positive : 0 < a) (h : one f b a p = some r)
    (bound : p+r.shape.width ≤ b.size) : Complete f a r := by
  unfold one at h
  simp only [guard,bind,Option.bind,pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  replace h := Option.some.inj h
  subst r
  let s := shape f a (b.extract p (p+12))
  have base : 12 ≤ s.data.pos := Nat.le_trans (Nat.le_add_right _ _) (aligned_ge _ _ positive)
  have body : s.data.stop ≤ s.width := aligned_ge _ _ positive
  have head : 12 ≤ s.width := Nat.le_trans base (Nat.le_trans (Nat.le_add_right _ _) body)
  change p+s.width ≤ b.size at bound
  change Complete f a ⟨b.extract p (p+s.width),s⟩
  simp [Complete,ByteArray.size_extract,Nat.min_eq_left bound,ByteArray.extract_extract,
    Nat.min_eq_left (Nat.add_le_add_left head p),head,body,s]

private theorem source (f : Format) (b : ByteArray) (a p n : Nat) (pos : 0 < a) :
    let s := parse f b a false n p
    p ≤ s.cursor ∧ s.tail = b.extract s.cursor b.size ∧
      (s.cursor ≤ b.size → ∀ r ∈ s.rows, Complete f a r) := by
  induction n generalizing p with
  | zero => simp [parse]
  | succ n ih =>
    simp only [parse]
    split
    · simp
    next minted e =>
      simp only [Bool.false_eq_true,ite_false,List.mem_cons]
      obtain ⟨advance,tail,valid⟩ := ih (p+minted.shape.width)
      refine ⟨by omega,tail,?_⟩
      intro bounded r found
      rcases found with rfl | rest
      · exact one_complete pos e (by omega)
      · exact valid bounded _ rest

/-- The actual original cursor supplies both frame validity and the empty tail. -/
theorem erase_at_end (power : a &&& (a-1) = 0) (lo : 4 ≤ a)
    (endpos : (scan f b a).2 = b.size) (unique : (scan f b a).1 = [d]) :
    let kept := (decode f b a).rows.filter (fun r => !r.selected)
    erase f b a d = some (some (join kept)) ∧ scan f (join kept) a = ([],(join kept).size) := by
  have ⟨_,tail,valid⟩ := source f b a 0 (b.size/12) (by omega)
  have decoded : decode f b a = parse f b a false (b.size/12) 0 := by simp [decode,Nat.max_eq_right lo,power]
  change (decode f b a).cursor = b.size at endpos
  rw [← decoded,endpos] at valid tail
  exact erase_complete rfl (valid (by omega)) (by simpa using tail) power lo unique

private theorem raw_of_one (h : one f b a p = some r) : r.raw = b.extract p (p+r.shape.width) := by
  simp only [one,guard,bind,Option.bind,pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases Option.some.inj h
  rfl

private theorem parse_rebuild (f : Format) (b : ByteArray) (a p n : Nat) (named : Bool) :
    let s := parse f b a named n p
    join s.rows s.tail = b.extract p b.size := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [parse]
    split
    · rfl
    next r e =>
      have piece : r.raw ++ b.extract (p+r.shape.width) b.size = b.extract p b.size := by
        rw [raw_of_one e,ByteArray.extract_append_extract,Nat.min_eq_left (by omega)]
        apply ByteArray.ext_getElem
        · simp; omega
        · intros; simp [ByteArray.getElem_extract]
      cases named
      · exact (congrArg (r.raw ++ ·) (ih (p+r.shape.width))).trans piece
      · exact piece

/-- Even a malformed tail, an overshoot in padding, and a named early stop
    retain the original byte representation exactly. -/
theorem rebuild (f : Format) (b : ByteArray) (a : Nat) (named : Bool) :
    let s := decode f b a named
    join s.rows s.tail = b := by
  simp only [decode]
  split
  · rfl
  · simpa using parse_rebuild f b (max 4 a) 0 (b.size/12) named

end FrameStream
