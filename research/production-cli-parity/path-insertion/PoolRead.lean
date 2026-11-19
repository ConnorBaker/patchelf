import Insertion
import Patchelf.Elf.ClassPlacement

namespace Patchelf.Research.ProductionInsertion
open Elf ClassView

/-- The single move in the ordinary, zero-advance, no-interpreter case. -/
abbrev copyPool (payload staged : ByteArray) (pos : Nat) :=
  payload.copySlice 0 staged pos payload.size

private theorem copy_eq (p b : ByteArray) (off : Nat) :
    copyPool p b off = b.extract 0 off ++ p ++ b.extract (off+p.size) b.size := by
  simp [copyPool, ByteArray.copySlice_eq_append]

theorem copied_pool (p b : ByteArray) (off : Nat) (inside : off ≤ b.size) :
    (Span.mk off p.size).bytes (copyPool p b off) = p := by
  let left := b.extract 0 off
  have sz : left.size = off := by simp [left, Nat.min_eq_left inside]
  rw [Span.bytes,copy_eq]
  change ((left ++ p) ++ _).extract off (off+p.size) = _
  rw [ByteArray.extract_append]
  have bound : (left ++ p).size = off+p.size := by simp [sz]
  simp only [bound,Nat.sub_self]
  have empty : (b.extract (off+p.size) b.size).extract (off-(off+p.size)) 0 = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.mpr (by simp)
  rw [empty,ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right sz.symm (by simp [sz])

theorem copy_size (p b : ByteArray) (off : Nat) (inside : off+p.size ≤ b.size) :
    (copyPool p b off).size = b.size := by
  rw [copy_eq]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem copy_frame (p b : ByteArray) (off i : Nat) (inside : off+p.size ≤ b.size)
    (outside : i < off ∨ off+p.size ≤ i) : (copyPool p b off)[i]? = b[i]? := by
  by_cases here : i < b.size
  · have endpos : i < (copyPool p b off).size := by simpa only [copy_size _ _ _ inside] using here
    rw [getElem?_pos (copyPool p b off) i endpos,getElem?_pos b i here]
    congr 1
    simp only [copy_eq]
    have left : (b.extract 0 off).size = off := by simp; omega
    have added : (b.extract 0 off ++ p).size = off+p.size := by simp only [ByteArray.size_append,left]
    rcases outside with lo | hi
    · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_left (by omega)]
      simp [ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract]
      congr 1
      omega
  · have lim : ¬i < (copyPool p b off).size := by simpa only [copy_size _ _ _ inside] using here
    rw [getElem?_neg (copyPool p b off) i lim,getElem?_neg b i here]

private theorem loop_congr {m : Type → Type} [Monad m] {α β : Type} (xs : List α) (x : β)
    (f g : α → β → m (ForInStep β)) (step : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs x f = forIn xs x g := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [step a (by simp)]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b => exact ih b (fun z hz => step z (by simp [hz]))

private theorem range_congr {m : Type → Type} [Monad m] {β : Type} (n : Nat) (x : β)
    (f g : Nat → β → m (ForInStep β)) (step : ∀ i < n, ∀ b, f i b = g i b) :
    forIn [:n] x f = forIn [:n] x g := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_congr _ _ _ _ (fun i hi => step i (by simpa [Std.Legacy.Range.size] using hi))

theorem read_frame (f : Format) (a b : ByteArray) (pos width : Nat)
    (same : ∀ j < width, a[pos+j]? = b[pos+j]?) : f.read a pos width = f.read b pos width := by
  unfold Format.read
  congr 2
  apply range_congr
  intro i hi k
  have j : f.digit width (width-1-i) < width := by unfold Format.digit; split <;> omega
  dsimp only
  rw [same _ j]

private theorem locate_end (schema : Schema) (slot : Slot) (base : Nat) :
    (schema.locate slot base).pos + (schema.locate slot base).len ≤ base + schema.size := by
  induction schema generalizing base with
  | nil => simp [Schema.locate, Schema.size]
  | cons head tail ih =>
    rcases head with ⟨label,width⟩
    by_cases hit : (label == slot) = true
    · simp [Schema.locate,hit,Schema.size]
    · have next := ih (base+width)
      simpa [Schema.locate,hit,Schema.size,Nat.add_assoc] using next

theorem program_fields_after_copy (v : View) (payload staged : ByteArray) (dest : Nat)
    (fit : dest+payload.size ≤ staged.size)
    (prior : v.pht.pos + v.segments.size*v.format.program.size ≤ dest)
    (i : Fin v.segments.size) :
    v.format.field (copyPool payload staged dest) v.format.program (v.phBase i) =
    v.format.field staged v.format.program (v.phBase i) := by
  funext slot
  unfold Format.field
  apply read_frame
  intro j hj
  apply copy_frame _ _ _ _ fit
  left
  have end_ := locate_end v.format.program slot (v.phBase i)
  have fits := Nat.mul_le_mul_right v.format.program.size (show i.val+1 ≤ v.segments.size from i.isLt)
  simp only [Nat.add_mul,Nat.one_mul] at fits
  unfold View.phBase at end_ hj ⊢
  omega

theorem backing_after_copy (v : View) (payload staged : ByteArray) (dest va size : Nat)
    (fit : dest+payload.size ≤ staged.size)
    (prior : v.pht.pos + v.segments.size*v.format.program.size ≤ dest) :
    v.backing (copyPool payload staged dest) va size = v.backing staged va size := by
  have bindSame {α β : Type} {x y : Except String α} (k : α → Except String β)
      (eq : x = y) : (x >>= k) = (y >>= k) := congrArg (· >>= k) eq
  unfold View.backing
  apply bindSame
  apply range_congr
  intro i inBounds a
  have fields : v.format.field (copyPool payload staged dest) v.format.program (v.phBase i) =
      v.format.field staged v.format.program (v.phBase i) :=
    program_fields_after_copy v payload staged dest fit prior ⟨i,inBounds⟩
  simp only [fields, copy_size _ _ _ fit]

private def contribution (owner : Nat) (span : Span) (i : Nat) (acc : Array Span) :
    Except String (ForInStep (Array Span)) :=
  .ok (.yield (if i = owner then acc.push span else acc))

private theorem gather (xs : List Nat) (owner : Nat) (span : Span) (acc : Array Span) :
    forIn xs acc (contribution owner span) =
    .ok (acc ++ (List.replicate (xs.count owner) span).toArray) := by
  induction xs generalizing acc with
  | nil => simp; rfl
  | cons i xs ih =>
    rw [List.forIn_cons]
    change forIn xs (if i = owner then acc.push span else acc) (contribution owner span) = _
    rw [ih]
    by_cases h : i = owner
    · subst i
      apply congrArg Except.ok
      apply Array.toList_inj.mp
      simp [List.replicate_succ,List.append_assoc]
    · simp [h]

/-- One declared load fully file-backs the election; the other loads are
    nominally separate. Geometry describes values, without calling backing. -/
structure SoleMapping (rows : Nat → Slot → Nat) (count fileSize va : Nat) (span : Span) (id : Fin count) : Prop where
  nonempty : 0 < span.len
  inside : span.within fileSize
  kind : rows id .kind = 1
  starts : rows id .address ≤ va
  ends : va + span.len ≤ rows id .address + min (rows id .fileSize) (rows id .memorySize)
  origin : rows id .offset + va - rows id .address = span.pos
  others : ∀ i : Fin count, i ≠ id → rows i .kind ≠ 1 ∨
    rows i .address + rows i .memorySize ≤ va ∨ va + span.len ≤ rows i .address

theorem selected_mapping (v : View) (b : ByteArray) (va : Nat) (span : Span) (id : Fin v.segments.size)
    (h : SoleMapping (fun i => v.format.field b v.format.program (v.phBase i)) v.segments.size b.size va span id) :
    v.backing b va span.len = .ok span := by
  let r := fun i => v.format.field b v.format.program (v.phBase i)
  have end_ : va + span.len ≤ r id .address + min (r id .fileSize) (r id .memorySize) := h.ends
  have covered : (decide (va ≥ r id .address) &&
      decide (va+span.len ≤ r id .address + min (r id .fileSize) (r id .memorySize))) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.starts,decide_eq_true end_⟩
  have elected : r id .offset + va - r id .address = span.pos := h.origin
  have ownerKind : r id .kind = 1 := h.kind
  have uniq (f : Nat → Array Span → Except String (ForInStep (Array Span)))
      (step : ∀ i < v.segments.size, ∀ a, f i a = contribution id span i a) :
      forIn [:v.segments.size] #[] f = .ok #[span] := by
    rw [range_congr _ _ _ _ step,Std.Legacy.Range.forIn_eq_forIn_range',gather]
    simp [Std.Legacy.Range.size,id.isLt]
  unfold View.backing
  dsimp only
  rw [uniq]
  · rfl
  · intro i hi a
    by_cases eq : i = id.val
    · subst i
      simp only [r] at covered elected ownerKind
      simp only [ownerKind,covered,elected,h.inside,contribution,
        show ((1 : Nat) != 1) = false by decide,Bool.false_eq_true,if_false,ite_true,pure_bind]
      split <;> rfl
    · have diff : (⟨i,hi⟩ : Fin _) ≠ id := by intro e; exact eq (congrArg Fin.val e)
      rcases h.others ⟨i,hi⟩ diff with no | space
      · change r i .kind ≠ 1 at no
        simp [contribution,eq,show v.format.field b v.format.program (v.phBase i) .kind ≠ 1 from no]; rfl
      · have notCovered : ¬(va ≥ r i .address ∧ va+span.len ≤ r i .address + min (r i .fileSize) (r i .memorySize)) := by
          have positive := h.nonempty
          change r i .address + r i .memorySize ≤ va ∨ va + span.len ≤ r i .address at space
          omega
        have noOverlap : (Span.mk va span.len).overlaps ⟨r i .address,r i .memorySize⟩ = false := by
          change r i .address + r i .memorySize ≤ va ∨ va + span.len ≤ r i .address at space
          simp [Span.overlaps]; omega
        change ((if _ then _ else _) : Except String _) = _
        split
        · simp [contribution,eq]; rfl
        · have uncovered : (decide (va ≥ r i .address) &&
              decide (va+span.len ≤ r i .address + min (r i .fileSize) (r i .memorySize))) = false := by
              simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not]; omega
          simp only [r] at noOverlap uncovered
          simp only [noOverlap,uncovered,Bool.false_eq_true,if_false,contribution,eq,pure_bind]
          rfl

private theorem locate_start (schema : Schema) (slot : Slot) (base : Nat) :
    base ≤ (schema.locate slot base).pos := by
  induction schema generalizing base with
  | nil => simp [Schema.locate]
  | cons head tail ih =>
    rcases head with ⟨label,width⟩
    by_cases hit : (label == slot) = true
    · simp [Schema.locate,hit]
    · simp only [Schema.locate,hit,Bool.false_eq_true,if_false]
      exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem field_after_copy (f : Format) (schema : Schema) (b p : ByteArray) (off base : Nat)
    (fit : off+p.size ≤ b.size) (apart : base+schema.size ≤ off ∨ off+p.size ≤ base) :
    f.field (copyPool p b off) schema base = f.field b schema base := by
  funext slot
  unfold Format.field
  apply read_frame
  intro j hj
  apply copy_frame _ _ _ _ fit
  have hi := locate_end schema slot base
  have lo := locate_start schema slot base
  omega

theorem rows_after_copy (f : Format) (b p : ByteArray) (off : Nat) (dyn : Span)
    (fit : off+p.size ≤ b.size) (apart : dyn.pos+dyn.len ≤ off ∨ off+p.size ≤ dyn.pos) :
    f.rows (copyPool p b off) dyn = f.rows b dyn := by
  have eqStep (i : Nat) (hi : i < dyn.len / f.dynamic.size) :
      f.field (copyPool p b off) f.dynamic (dyn.pos+i*f.dynamic.size) =
      f.field b f.dynamic (dyn.pos+i*f.dynamic.size) := by
    apply field_after_copy _ _ _ _ _ _ fit
    have lim := Nat.mul_le_mul_right f.dynamic.size (show i+1 ≤ dyn.len/f.dynamic.size from hi)
    have floor := Nat.div_mul_le_self dyn.len f.dynamic.size
    simp only [Nat.add_mul,Nat.one_mul] at lim
    omega
  have stepEq (n : Nat) {α β : Type} (init : α)
      (a b : Nat → α → Except String (ForInStep α)) (finish : α → Except String β)
      (same : ∀ i < n, ∀ acc, a i acc = b i acc) :
      (forIn [:n] init a >>= finish) = (forIn [:n] init b >>= finish) :=
    congrArg (· >>= finish) (range_congr n init a b same)
  unfold Format.rows
  simp only [copy_size _ _ _ fit]
  split
  · simp only [pure_bind]
    apply stepEq
    intro i hi acc
    rw [eqStep i hi]
  · simp only [bind, Except.bind]

/-- The portion of runtimeStrings that elects the table after the DYNAMIC
    prefix has been decoded. This is the identical selector body. -/
abbrev coordinate (rows : Array (Nat × Nat)) (tag : Nat) : Except String Nat := do
  let ix ← uniqueIndex rows (fun (k,_) => k == tag) "runtime string-table coordinate"
  let some (_,value) := rows[ix]? | throw "missing tag"
  pure value

/-- After the preceding DYNAMIC and field stages, the remaining interpretation
    follows from LOAD geometry, the physical copy and the old reference meaning.
    No target pool lookup, backing success or returned string vector is assumed. -/
theorem runtime_after_copy (v : View) (staged pool : ByteArray) (off va : Nat)
    (s : String) (force : Bool) (oldRows : Array (Nat × Nat)) (refs : Array (Nat × ByteArray))
    (id owner : Fin v.segments.size) (dyn : Span)
    (old : refStrings pool oldRows = .ok refs) (safe : StringTable.NoNullBytes s.toUTF8)
    : let letPayload := pool ++ s.toUTF8.push 0
      let letRows := (oldRows.map (movePool va (pool.size+s.toUTF8.size+1))).push
        ((if force then 15 else 29),pool.size)
      let letOut := copyPool letPayload staged off
      ∀ (_fit : off+letPayload.size ≤ staged.size)
    (_before : v.pht.pos + v.segments.size*v.format.program.size ≤ off)
    (_mapping : SoleMapping (fun i => v.format.field staged v.format.program (v.phBase i))
      v.segments.size staged.size va ⟨off,letPayload.size⟩ owner)
    (_elect : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok id.val)
    (_table : v.backing staged (v.format.field staged v.format.program (v.phBase id) .address)
      (v.format.field staged v.format.program (v.phBase id) .fileSize) = .ok dyn)
    (_origin : dyn.pos = v.format.field staged v.format.program (v.phBase id) .offset)
    (_apart : dyn.pos+dyn.len ≤ off ∨ off+letPayload.size ≤ dyn.pos)
    (_priorRows : v.format.rows staged dyn = .ok letRows)
    (_strtab : coordinate letRows 5 = .ok va)
    (_strsz : coordinate letRows 10 = .ok letPayload.size),
    runtimeStrings v letOut = .ok (refs.push ((if force then 15 else 29),s.toUTF8)) := by
  intro letPayload letRows letOut fit before mapping elect table origin apart priorRows strtab strsz
  dsimp only [letOut] at ⊢
  unfold runtimeStrings
  simp only [elect, bind, Except.bind, pure, Except.pure]
  rw [program_fields_after_copy _ _ _ _ fit before id,backing_after_copy _ _ _ _ _ _ fit before, table]
  dsimp only
  rw [origin]
  simp only [beq_self_eq_true,need,ite_true,pure,Except.pure,rows_after_copy _ _ _ _ _ fit apart,priorRows]
  change (do
    let addr ← coordinate letRows 5
    let len ← coordinate letRows 10
    let span ← v.backing _ addr len
    refStrings (span.bytes _) letRows) = _
  rw [strtab,strsz]
  dsimp only [bind, Except.bind]
  rw [backing_after_copy _ _ _ _ _ _ fit before,selected_mapping _ _ _ _ _ mapping]
  dsimp only [bind, Except.bind]
  rw [copied_pool _ _ _ (by omega)]
  exact insertion_references pool oldRows va s refs old force safe

/-- The actual public class reader traverses just the elected tables. The
    subsequent index bounds come from its header; expose them to simplification. -/
private theorem except_range_congr (n : Nat) {α : Type} (acc : α)
    {a b : Nat → α → Except String (ForInStep α)}
    (h : ∀ i < n, ∀ x, a i x = b i x) :
    forIn [:n] acc a = forIn [:n] acc b := range_congr _ _ _ _ h

private theorem extract_frame (b p : ByteArray) (off at_ len : Nat) (fit : off+p.size ≤ b.size)
    (inside : at_+len ≤ b.size) (apart : at_+len ≤ off ∨ off+p.size ≤ at_) :
    (copyPool p b off).extract at_ (at_+len) = b.extract at_ (at_+len) := by
  have room : at_+len ≤ (copyPool p b off).size := by simpa only [copy_size _ _ _ fit] using inside
  apply (ByteArray.extract_eq_extract_iff_getElem room inside).2
  intro k hk
  have hit := copy_frame p b off (at_+k) fit (by omega)
  simpa [getElem?_pos (copyPool p b off) (at_+k) (by omega),
    getElem?_pos b (at_+k) (by omega)] using hit

theorem view_after_copy (b p : ByteArray) (off : Nat) (fit : off+p.size ≤ b.size)
    (ident : b.extract 0 4 = Layout.magic) (cls : b[4]? = some 2)
    (ord : b[5]? = some 1) (ver : b[6]? = some 1) :
    let f := Format.mk true false
    let h := f.field b f.header 0
    (f.header.size ≤ off) →
    (∀ i < h .phnum, h .phoff+i*h .phentsize+f.program.size ≤ off) →
    (∀ i < h .shnum, off+p.size ≤ h .shoff+i*h .shentsize) →
    view (copyPool p b off) = view b := by
  intro f h eh ph sh
  have emin : 64 ≤ off := eh
  have magic : (copyPool p b off).extract 0 4 = Layout.magic :=
    (extract_frame b p off 0 4 fit (by omega) (Or.inl (by omega))).trans ident
  have get (i : Nat) (small : i < 7) := copy_frame p b off i fit (Or.inl (by omega))
  have hd := field_after_copy f f.header b p off 0 fit (Or.inl eh)
  have prog (i : Nat) (hi : i < h .phnum) :=
    field_after_copy f f.program b p off (h .phoff+i*h .phentsize) fit (Or.inl (ph i hi))
  have sec (i : Nat) (hi : i < h .shnum) :=
    field_after_copy f f.sectionTable b p off (h .shoff+i*h .shentsize) fit (Or.inr (sh i hi))
  have e1 : ((1 : UInt8) == 2) = false := by decide
  have e2 : ((2 : UInt8) == 1) = false := by decide
  have em : (Layout.magic == Layout.magic) = true := by decide
  unfold view
  simp only [magic,ident,get 4 (by decide),get 5 (by decide),get 6 (by decide),cls,ord,ver,
    beq_self_eq_true,Bool.and_self,ite_true,pure_bind,
    copy_size _ _ _ fit,e1,e2,em,Bool.false_or,Bool.true_or]
  dsimp only [f] at hd
  simp only [hd]
  split
  · split
    · split
      · have congrLoop {α β : Type} (n : Nat) (init : α)
            (a b : Nat → α → Except String (ForInStep α)) (k l : α → Except String β)
            (steps : ∀ i < n, ∀ acc, a i acc = b i acc) (rest : ∀ x, k x = l x) :
            (forIn [:n] init a >>= k) = (forIn [:n] init b >>= l) := by
          rw [except_range_congr _ _ steps,funext rest]
        apply congrLoop
        · intro i hi acc
          rw [prog i hi]
        · intro arr
          apply congrLoop
          · intro i hi acc
            rw [sec i hi]
          · intro arr
            rfl
      · simp only [bind, Except.bind]
    · simp only [bind, Except.bind]
  · simp only [bind, Except.bind]

/-- A fresh linked-section lookup reads the section names from their own
    file span. PHT/SHT identity alone does not protect those bytes. -/
theorem section_after_copy (v : View) (b p : ByteArray) (off : Nat) (ns : ClassView.Section)
    (fit : off+p.size ≤ b.size) (names : v.sections[v.names]? = some ns)
    (inside : ns.file.pos+ns.file.len ≤ b.size)
    (apart : ns.file.pos+ns.file.len ≤ off ∨ off+p.size ≤ ns.file.pos) (name : String) :
    v.section (copyPool p b off) name = v.section b name := by
  unfold View.section
  simp only [names]
  unfold Span.bytes
  rw [extract_frame b p off ns.file.pos ns.file.len fit inside apart]

/-- Read the output anew from byte zero and execute both production consumers. -/
theorem fresh_strings_after_copy (stage pool : ByteArray) (off va : Nat)
    (s : String) (force : Bool) (oldRows : Array (Nat × Nat)) (refs : Array (Nat × ByteArray))
    (v : View) (id owner : Fin v.segments.size) (dyn str ns : ClassView.Section)
    (old : refStrings pool oldRows = .ok refs) (safe : StringTable.NoNullBytes s.toUTF8)
    (parsed : view stage = .ok v) (ident : stage.extract 0 4 = Layout.magic)
    (cls : stage[4]? = some 2) (ord : stage[5]? = some 1) (ver : stage[6]? = some 1) :
    let f := Format.mk true false
    let h := f.field stage f.header 0
    let payload := pool ++ s.toUTF8.push 0
    let rows := (oldRows.map (movePool va (pool.size+s.toUTF8.size+1))).push
      ((if force then 15 else 29),pool.size)
    let output := copyPool payload stage off
    let expected := refs.push ((if force then 15 else 29),s.toUTF8)
    ∀ (_fit : off+payload.size ≤ stage.size) (_eh : f.header.size ≤ off)
    (_ph : ∀ i < h .phnum, h .phoff+i*h .phentsize+f.program.size ≤ off)
    (_sh : ∀ i < h .shnum, off+payload.size ≤ h .shoff+i*h .shentsize)
    (_before : v.pht.pos+v.segments.size*v.format.program.size ≤ off)
    (_mapping : SoleMapping (fun i => v.format.field stage v.format.program (v.phBase i))
      v.segments.size stage.size va ⟨off,payload.size⟩ owner)
    (_elect : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok id.val)
    (_table : v.backing stage (v.format.field stage v.format.program (v.phBase id) .address)
      (v.format.field stage v.format.program (v.phBase id) .fileSize) = .ok dyn.file)
    (_origin : dyn.file.pos = v.format.field stage v.format.program (v.phBase id) .offset)
    (_apart : dyn.file.pos+dyn.file.len ≤ off ∨ off+payload.size ≤ dyn.file.pos)
    (_priorRows : v.format.rows stage dyn.file = .ok rows)
    (_strtab : coordinate rows 5 = .ok va) (_strsz : coordinate rows 10 = .ok payload.size)
    (_names : v.sections[v.names]? = some ns) (_namesInside : ns.file.pos+ns.file.len ≤ stage.size)
    (_namesApart : ns.file.pos+ns.file.len ≤ off ∨ off+payload.size ≤ ns.file.pos)
    (_dynamic : v.section stage ".dynamic" = .ok dyn) (_string : v.section stage ".dynstr" = .ok str)
    (_dk : dyn.kind = 6) (_sk : str.kind = 3) (_link : v.sections[dyn.link]? = some str)
    (_span : str.file = ⟨off,payload.size⟩),
    (do let checked ← view output
        return (← checked.dynamicStrings output, ← runtimeStrings checked output)) =
      (.ok (expected,expected) : Except String _) := by
  intro f h payload rows output expected fit eh ph sh before mapping elect table origin apart priorRows
    strtab strsz names inside nameApart dynamic string dk sk link span
  have newView : view output = .ok v :=
    (view_after_copy stage payload off fit ident cls ord ver eh ph sh).trans parsed
  have run := runtime_after_copy v stage pool off va s force oldRows refs id owner dyn.file old safe
    fit before mapping elect table origin apart priorRows strtab strsz
  have lookup := section_after_copy v stage payload off ns fit names inside nameApart
  have sectionRefl : (some str == some str) = true := by
    rcases str with ⟨a,b,⟨c,d⟩,e,g⟩
    simp [BEq.beq,ClassView.instBEqSection.beq,ClassView.instBEqSpan.beq,Option.instBEq.beq]
  change runtimeStrings v output = .ok expected at run
  have localView : v.dynamicStrings output = .ok expected := by
    unfold View.dynamicStrings
    dsimp only [output]
    rw [lookup,dynamic]
    dsimp only [bind,Except.bind]
    simp only [dk,show ((6 : Nat) == 8) = false by decide,Bool.false_eq_true,if_false]
    rw [lookup,string]
    dsimp only [bind,Except.bind]
    simp only [sk,link,beq_self_eq_true,Bool.and_self]
    rw [rows_after_copy _ _ _ _ _ fit apart,priorRows,span,copied_pool _ _ _ (by omega)]
    simp only [sectionRefl,Bool.and_self,ite_true,pure,Except.pure]
    exact insertion_references pool oldRows va s refs old force safe
  simp only [newView,bind,Except.bind,localView,run]
  rfl
