import CarrierAssignments
import ResidualFile

namespace SharedRealization
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition DedicatedSource OccurrenceErase
open ResidualFile DedicatedReads DedicatedDirectory
open private fromE start span acquire acquireWith from DedicatedResources
open private originAt from Editor.ResolutionView
open private unreferenced from Editor.ResolutionErase

abbrev Retirement := DedicatedRealization.Retirement

abbrev contents (m : Meaning) := (residual m).2.getD ([],[])

structure Source (src : ByteArray) (observe := OccurrenceErase.observe?) (origin := originAt) where
  original : Bindings
  observed : observe src = some original
  s : OriginalTable src false
  t : OriginalTable src true
  labels : Entry
  ls : Section.stringTable (start src) s.rows = .ok labels
  old : Removal.Original src
  row : ByteArray
  projected : Entry
  rowWidth : row.size = t.spec.stride
  rowRead : readEntry (format (start src)) src.size true t.base row = .ok projected
  inactive : projected.kind ≠ 1 ∧ projected.kind ≠ 2
  needs : CarrierAssignments.Need (CarrierAssignments.packets src.size (erasedRows s.base s.rows)
    (replacedRows t.base projected t.rows) origin) (contents original.meaning)
  supplied : Plan
  supply : Carrier.supply src needs.cells = some supplied

abbrev Source.meaning (o : Source src observe origin) := o.original.meaning

/-- Physical byte retirement belongs to the original occurrence in each reader.
    The nominal window and mapped windows may be disjoint. -/
def frames (original : Bindings) := original.programs.flatMap fun (p,r,worlds) =>
  ((p.file,r) :: worlds.reduceOption).filterMap fun (a,v) => v.frame.map fun f => Area.mk (a.pos+f.pos) f.len

def Source.backings (o : Source src observe origin) (policy : Retirement) :=
  o.s.selected.file :: (if policy = .elected then frames o.original else [])

def Source.assignment (o : Source src observe origin) : Nat × ByteArray :=
  (o.t.spec.pos,substituted ((span o.t.spec).bytes src) o.t.spec.stride o.t.ordinal o.row)

def Source.writes (o : Source src observe origin) (policy : Retirement) :=
  o.assignment :: o.s.assignment ::
    ((o.backings policy).map (fun a => (a.pos,blankBytes a.len)) ++ o.supplied.writes).eraseDups

def Source.storage? (o : Source src observe origin) (policy : Retirement) :=
  ResidualFile.storage? o.old o.s.rows o.t.rows o.s.base (o.writes policy)

def Source.plan (o : Source src observe origin) (extra : List Area) (policy : Retirement) (external : List Area) : Plan :=
  ⟨o.writes policy,⟨0,64⟩ :: o.labels.file :: (extra ++ external ++ o.supplied.held)⟩

private theorem original_format (src : ByteArray) : format (start src) = format src := by
  have byte (j : Nat) (small : j < 64) : (src.extract 0 64)[j]? = src[j]? := by
    by_cases h : j < src.size <;> simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
  simp only [start,Area.bytes,Area.stop,Nat.zero_add,format,byte 4 (by decide),byte 5 (by decide)]

theorem Source.assignment_size (o : Source src observe origin) : o.assignment.2.size = o.t.spec.stride*o.t.spec.count :=
  (substituted_size _ _ _ _ o.rowWidth (by
    rw [o.t.full]
    simpa [Nat.succ_mul,Nat.mul_comm o.t.spec.stride] using
      Nat.mul_le_mul_right o.t.spec.stride (Nat.succ_le_of_lt o.t.bounded))).trans o.t.full

theorem Source.decoded (o : Source src observe origin) :
    table (view src.size o.t.spec o.assignment.2) (start src) true =
      .ok (o.t.area,replacedRows o.t.base o.projected o.t.rows) :=
  table_substitute _ _ _ _ _ _ o.t.specRead o.t.full o.t.bounded o.rowWidth o.rowRead o.t.decoded

theorem Source.licensed (o : Source src observe origin) (room : (o.plan extra policy external).room src) :
    let p := o.plan extra policy external
    ∀ x ∈ o.needs.cells, Reads (p.claims src) (fetch x.1) x.2 ∧ x.1.bytes (emit src p.writes) = x.2 := by
  let p := o.plan extra policy external
  dsimp only
  rintro ⟨a,b⟩ m
  rcases Carrier.supply_claim o.supply m with ⟨held,original⟩ | ⟨written,wide⟩
  · have h : a ∈ p.held := by simp [p,Source.plan,held]
    exact ⟨original ▸ retained room h,((p.from_room room).2.2 _ h).trans original⟩
  · have w : (a.pos,b) ∈ p.writes := by simp [p,Source.plan,Source.writes,written]
    have r := assigned room w
    have physical := (p.from_room room).2.1 _ w
    obtain ⟨pos,len⟩ := a
    dsimp at wide
    subst len
    exact ⟨r,physical⟩

/-- A single original acquisition is shared by all offers and their subscribers. -/
structure Roots (src : ByteArray) (observe : ByteArray → Option Bindings) where
  b : Bindings
  read : observe src = some b
  old : Removal.Original src
  s : OriginalTable src false
  t : OriginalTable src true
  labels : Entry
  ls : Section.stringTable (start src) s.rows = .ok labels
  p : Entry
  file : Record
  pages : List (Option Record)
  base : p.base = t.base
  note : p.kind = 4
  stride : (format src).stride true = t.spec.stride

def roots? (src : ByteArray) (observe : ByteArray → Option Bindings) : Option (Roots src observe) := do
  let ⟨b,read⟩ ← (observe src).attach
  let [(p,r,ws)] := b.programs.filter (fun (_,r,ws) => r.frame.isSome || ws.any (·.any (·.2.frame.isSome))) | none
  let s ← acquire src b.meaning false
  let ⟨t,_⟩ ← acquireWith src b.meaning true (fun _ _ => some p)
  let ⟨labels,ls⟩ ← fromE (Section.stringTable (start src) s.rows)
  guard (← (unreferenced (format src) src s.rows s.ordinal).toOption)
  guard (s.selected.base == b.named.base && b.sections.any (·.2.consumed))
  let old ← Removal.original? src
  if h : p.base = t.base ∧ p.kind = 4 ∧ (format src).stride true = t.spec.stride then
    return ⟨b,read,old,s,t,labels,ls,p,r,ws.map (Option.map Prod.snd),h.1,h.2.1,h.2.2⟩
  else none

def Roots.install? (g : Roots src observe) (origin : Nat → Array Entry → Entry → Nat → Option Area)
    (row : ByteArray) (projected : Entry) (width : row.size = g.t.spec.stride)
    (decoded : readEntry (format (start src)) src.size true g.t.base row = .ok projected)
    (inactive : projected.kind ≠ 1 ∧ projected.kind ≠ 2) : Option (Source src observe origin) := do
  let needs ← CarrierAssignments.packets? src.size (erasedRows g.s.base g.s.rows)
    (replacedRows g.t.base projected g.t.rows) (contents g.b.meaning) origin
  let ⟨supplied,supply⟩ ← (Carrier.supply src needs.cells).attach
  return ⟨g.b,g.read,g.s,g.t,g.labels,g.ls,g.old,row,projected,width,decoded,inactive,needs,supplied,supply⟩

end SharedRealization
