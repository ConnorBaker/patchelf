import Scalar
import Room
namespace Patchelf.Research.Growth
open Elf ClassView ClassWrites ProductionInsertion
/-- Physical origins from the source table, with the field that will encode each origin. -/
structure Origin where
  schema : Schema
  base : Nat
  slot : Slot
  value : Nat
def headerOrigins (v : View) : List Origin :=
  [(Slot.phoff,v.pht.pos),(.shoff,v.sht.pos)].map fun (k,n) => ⟨v.format.header,0,k,n⟩
def progOrigin (v : View) (src : ByteArray) (i : Nat) : Origin :=
  ⟨v.format.program,v.phBase i,.offset,v.format.field src v.format.program (v.phBase i) .offset⟩
def secOrigin (v : View) (src : ByteArray) (i : Nat) : Origin :=
  ⟨v.format.sectionTable,v.shBase i,.offset,v.format.field src v.format.sectionTable (v.shBase i) .offset⟩
def Origin.canMove (o : Origin) (size cut advance : Nat) (keep : Nat → Prop) :=
  cut ≤ o.value → Fits o.schema o.base size o.slot (o.value+advance) ∧
    ∀ j, keep j → j < (o.schema.locate o.slot o.base).pos ∨
      (o.schema.locate o.slot o.base).pos+(o.schema.locate o.slot o.base).len ≤ j
def Keeps (b src : ByteArray) (p : Nat → Prop) := b.size=src.size ∧ ∀ j, p j → b[j]?=src[j]?
def Ok (x : Except String α) (p : α → Prop) := ∃ v, x=.ok v ∧ p v
theorem bindOk {x : Except String α} {p : α → Prop} {f : α → Except String β}
    (a : Ok x p) (b : ∀ v, p v → Ok (f v) q) : Ok (x >>= f) q := by
  obtain ⟨v,h,hv⟩ := a
  rw [h]
  exact b v hv
theorem listOk (xs : List α) (f : α → β → Except String (ForInStep β)) (p : β → Prop)
    (each : ∀ x ∈ xs, ∀ b, p b → ∃ v, f x b=.ok (.yield v) ∧ p v) (b : β) (hb : p b) :
    Ok (forIn xs b f) p := by
  induction xs generalizing b with
  | nil => exact ⟨b,rfl,hb⟩
  | cons a as ih =>
    obtain ⟨v,h,hv⟩ := each a (by simp) b hb
    rw [List.forIn_cons,h]
    exact ih (fun x hx => each x (by simp [hx])) v hv
theorem rangeOk (n : Nat) (f : Nat → β → Except String (ForInStep β)) (p : β → Prop)
    (each : ∀ i : Fin n, ∀ b, p b → ∃ v, f i b=.ok (.yield v) ∧ p v) (b : β) (hb : p b) :
    Ok (forIn [:n] b f) p := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact listOk _ f p (fun i h => each ⟨i,by simpa [Std.Legacy.Range.size] using h⟩) b hb
private def issue (put : PutField α) (cut n : Nat) (o : Origin) (b : α) : Except String (ForInStep α) :=
  if o.value ≥ cut then do
    let next ← put b o.schema o.base o.slot (o.value+n)
    return .yield next
  else return .yield b

private theorem issue_ok (put : PutField α) (I : α → Prop) (o : Origin) (h : o.canMove size cut n keep) (b : α) (hb : I b)
    (word : ∀ s base slot value acc, I acc → Fits s base size slot value →
      (∀ j, keep j → j<(s.locate slot base).pos ∨ (s.locate slot base).pos+(s.locate slot base).len≤j) →
      ∃ acc', put acc s base slot value=.ok acc' ∧ I acc') :
    ∃ next, issue put cut n o b = .ok (.yield next) ∧ I next := by
  unfold issue
  split
  · rename_i ge
    obtain ⟨fit,apart⟩ := h ge
    obtain ⟨next,written,ok⟩ := word _ _ _ _ _ hb fit apart
    exact ⟨next,by rw [written]; rfl,ok⟩
  · exact ⟨b,rfl,hb⟩

def nextAlign (cut : Nat) (fields : Nat → Slot → Nat) (acc i : Nat) :=
  if fields i .offset ≥ cut then Nat.lcm acc (max 1 (fields i .alignment)) else acc
def alignment (v : View) (src : ByteArray) (cut page : Nat) : Nat :=
  let prog := fun i => v.format.field src v.format.program (v.phBase i)
  let sec := fun i => v.format.field src v.format.sectionTable (v.shBase i)
  let aligned := (List.range v.segments.size).foldl (nextAlign cut prog) page
  (List.range v.sections.size).foldl (nextAlign cut sec) aligned

private theorem align_eq (cut : Nat) (fs : Nat → Slot → Nat) (n seed : Nat) :
    forIn [:n] seed (fun i acc => if fs i .offset ≥ cut then
      pure (.yield (Nat.lcm acc (max 1 (fs i .alignment)))) else pure (.yield acc)) =
    (Except.ok ((List.range n).foldl (nextAlign cut fs) seed) : Except String Nat) := by
  have step (i acc) : (if fs i .offset ≥ cut then pure (.yield (Nat.lcm acc (max 1 (fs i .alignment))))
      else pure (.yield acc) : Except String (ForInStep Nat)) = pure (.yield (nextAlign cut fs acc i)) := by
    unfold nextAlign; split <;> rfl
  simp only [step,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size,Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,←List.range_eq_range']
  rfl

def free (v : View) (src : ByteArray) (area : Span) :=
  area.within src.size && !(occupied v).any (·.overlaps area) && (area.bytes src).data.all (· == 0)
def advance (v : View) (src : ByteArray) (area : Span) (page : Nat) :=
  if free v src area then 0 else Layout.roundUp area.len (alignment v src area.pos page)
def FitsGeometry (v : View) (src : ByteArray) (a : Span) (page : Nat) (p : Nat → Prop) :=
  (∀ i : Fin (metadata v).size, !(metadata v)[:i].toArray.any (·.overlaps (metadata v)[i]) &&
      !(fileSections v).any (fun s => (metadata v)[i].overlaps s.file)) ∧
  (∀ i : Fin (fileSections v).size, !(fileSections v)[:i].toArray.any (fun t => (fileSections v)[i].file.overlaps t.file)) ∧
  (free v src a=false →
    let d := advance v src a page
    (decide (a.pos ≤ src.size) && !(occupied v).any (fun s => s.pos < a.pos && a.pos < s.pos+s.len))=true ∧
    d ≤ 16*1024*1024 ∧ (∀ h∈headerOrigins v, Origin.canMove h src.size a.pos d p) ∧
    (∀ i : Fin v.segments.size, (progOrigin v src i).canMove src.size a.pos d p) ∧
    (∀ i : Fin v.sections.size, (secOrigin v src i).canMove src.size a.pos d p))

theorem afterCheck (n : Nat) (f : Nat → Unit → Except String (ForInStep Unit)) (k : Unit → Except String α)
    (each : ∀ i : Fin n, f i () = .ok (.yield ())) : (forIn [:n] () f >>= k) = k () := by
  obtain ⟨v,h,_⟩ := rangeOk n f (fun _ => True) (fun i _ _ => ⟨(),each i,trivial⟩) () trivial
  cases v
  rw [h]; rfl
private theorem needStep (x : Bool) (m : String) (hx : x=true) :
    (do need x m; pure (.yield ()) : Except String (ForInStep Unit)) = .ok (.yield ()) := by rw [hx]; rfl
private theorem okBind {k : α → Except ε β} {x : α} : (Except.ok x >>= k) = k x := rfl
private theorem finish {x : Except String (Nat × α)} {d : Nat} {p : α → Prop}
    (h : Ok x (fun z => z.1=d ∧ p z.2)) : ∃ b, x=.ok (d,b) ∧ p b := by
  obtain ⟨⟨k,b⟩,ok,same,post⟩ := h
  exact ⟨b,same ▸ ok,post⟩
set_option maxHeartbeats 2000000 in
theorem room_source (v : View) (src : ByteArray) (area : Span) (page : Nat) (keep : Nat → Prop)
    (resources : FitsGeometry v src area page keep) (put : PutField α) (I : α → Prop) (start : α) (initial : I start)
    (word : ∀ s base slot value acc, I acc → Fits s base src.size slot value →
      (∀ j, keep j → j<(s.locate slot base).pos ∨ (s.locate slot base).pos+(s.locate slot base).len≤j) →
      ∃ acc', put acc s base slot value=.ok acc' ∧ I acc') :
    ∃ out, roomFields v src start area page put=.ok (advance v src area page,out) ∧ I out := by
  obtain ⟨headers,sections,branch⟩ := resources
  have hd := advance v src area page
  unfold roomFields
  rw [afterCheck]
  · rw [afterCheck]
    · change ∃ _, (if free v src area then _ else _) = _ ∧ _
      cases h : free v src area with
      | true =>
        simp only [if_true,advance,h]
        exact ⟨start,rfl,initial⟩
      | false =>
        obtain ⟨cut,budget,heads,progs,secs⟩ := branch h
        simp only [Bool.false_eq_true,if_false]
        simp only [cut,need,pure_bind]
        rw [align_eq]
        simp only [ite_true,pure_bind,okBind,align_eq]
        let d := Layout.roundUp area.len (alignment v src area.pos page)
        have deq : advance v src area page=d := by simp [advance,h,d]
        rw [deq] at budget heads progs secs ⊢
        have bd : decide (d ≤ 16*1024*1024)=true := decide_eq_true budget
        simp only [show Layout.roundUp area.len ((List.range v.sections.size).foldl _ ((List.range v.segments.size).foldl _ page)) = d from rfl,bd,ite_true,pure_bind]
        apply finish
        apply bindOk (p := I)
        · unfold foldOrigins
          apply bindOk (p := I)
          · apply listOk _ _ _ _ start initial
            rintro ⟨k,n⟩ mem b ok
            apply issue_ok put I ⟨v.format.header,0,k,n⟩ _ b ok word
            apply heads
            exact List.mem_map.mpr ⟨_,mem,rfl⟩
          intro b ok
          apply bindOk (p := I)
          · apply rangeOk _ _ _ _ b ok
            intro i b ok
            exact issue_ok put I _ (progs i) b ok word
          intro b ok
          apply bindOk (p := I)
          · apply rangeOk _ _ _ _ b ok
            intro i b ok
            exact issue_ok put I _ (secs i) b ok word
          intro b ok
          exact ⟨b,rfl,ok⟩
        intro b ok
        exact ⟨(d,b),rfl,rfl,ok⟩
    · intro i
      rw [Array.getElem?_eq_getElem i.isLt]
      exact needStep _ _ (sections i)
  · intro i
    rw [Array.getElem?_eq_getElem i.isLt]
    exact needStep _ _ (headers i)
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.room_source
