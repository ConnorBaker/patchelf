import CarrierAssignments
import DedicatedRealization
import ResidualFile

namespace SharedRealization
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition DedicatedSource OccurrenceErase
open ResidualFile DedicatedReads DedicatedDirectory
open private fromE start span acquire acquireWith amendedReads has held_of_has note_answer from DedicatedResources
open private zero_size zero_row from DedicatedDirectory
open private noteEntries from Editor.ResolutionView
open private unreferenced from Editor.ResolutionErase

abbrev Retirement := DedicatedRealization.Retirement

abbrev contents (m : Meaning) := (residual m).2.getD ([],[])

structure Source (src : ByteArray) where
  original : Bindings
  observed : observe? src = some original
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
    (replacedRows t.base projected t.rows)) (contents original.meaning)
  supplied : Plan
  supply : Carrier.supply src needs.cells = some supplied

abbrev Source.meaning (o : Source src) := o.original.meaning

theorem Source.read (o : Source src) : interpret src = some o.meaning := by
  simp [interpret,o.observed,Source.meaning]

/-- Physical byte retirement belongs to the original occurrence in each reader.
    The nominal window and mapped windows may be disjoint. -/
def frames (original : Bindings) := original.programs.flatMap fun (p,r,worlds) =>
  ((p.file,r) :: worlds.reduceOption).filterMap fun (a,v) => v.frame.map fun f => Area.mk (a.pos+f.pos) f.len

def Source.backings (o : Source src) (policy : Retirement) :=
  o.s.selected.file :: (if policy = .elected then frames o.original else [])

def Source.assignment (o : Source src) : Nat × ByteArray :=
  (o.t.spec.pos,substituted ((span o.t.spec).bytes src) o.t.spec.stride o.t.ordinal o.row)

def Source.writes (o : Source src) (policy : Retirement) :=
  o.assignment :: o.s.assignment ::
    ((o.backings policy).map (fun a => (a.pos,blankBytes a.len)) ++ o.supplied.writes).eraseDups

def Source.storage? (o : Source src) (policy : Retirement) :=
  ResidualFile.storage? o.old o.s.rows o.t.rows o.s.base (o.writes policy)

def Source.plan (o : Source src) (extra : List Area) (policy : Retirement) (external : List Area) : Plan :=
  ⟨o.writes policy,⟨0,64⟩ :: o.labels.file :: (extra ++ external ++ o.supplied.held)⟩

private theorem original_format (src : ByteArray) : format (start src) = format src := by
  have byte (j : Nat) (small : j < 64) : (src.extract 0 64)[j]? = src[j]? := by
    by_cases h : j < src.size <;> simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
  simp only [start,Area.bytes,Area.stop,Nat.zero_add,format,byte 4 (by decide),byte 5 (by decide)]

private def amendment? (t : OriginalTable src true) (p : Entry) (drop : Bool) (shift width : Nat) :
    Option {v : ByteArray × Entry // v.1.size = t.spec.stride ∧
      readEntry (format (start src)) src.size true t.base v.1 = .ok v.2 ∧ v.2.kind ≠ 1 ∧ v.2.kind ≠ 2} := do
  if g : t.spec.stride = (format src).stride true ∧ p.base = t.base ∧ p.kind = 4 then
    if drop then
      return ⟨(blankBytes t.spec.stride,blank t.base),zero_size _,by
        rw [original_format,g.1]; exact zero_row ..,by simp [blank],by simp [blank]⟩
    let ⟨row,encoded⟩ ← (DedicatedDirectory.header? src p shift width).attach
    have proof := header_decodes encoded
    return ⟨(row,shortened p shift width),proof.1.trans g.1.symm,
      by simpa [original_format,← g.2.1] using proof.2,
      by simp [shortened,g.2.2],by simp [shortened,g.2.2]⟩
  else none

/-- Keep the occurrence bindings elected by the original readers. The offered
    geometry fixes sites only. Their new bytes come from the ordered residual. -/
def source? (src : ByteArray) (stay := false) : Option (Source src) := do
  let ⟨b,original⟩ ← (observe? src).attach
  let m := b.meaning
  let [(p,r,worlds)] := b.programs.filter (fun (_,r,ws) =>
    r.frame.isSome || ws.any (·.any (·.2.frame.isSome))) | none
  let rs := worlds.map (Option.map Prod.snd)
  let s ← acquire src m false
  let ⟨t,_⟩ ← acquireWith src m true (fun _ _ => some p)
  let ⟨labels,ls⟩ ← fromE (Section.stringTable (start src) s.rows)
  guard (← (unreferenced (format src) src s.rows s.ordinal).toOption)
  guard (s.selected.base == b.named.base && b.sections.any (·.2.consumed))
  let old ← Removal.original? src
  let width ← programWidth p.file.len r rs
  let ⟨(row,projected),widthOk,dr,inactive⟩ ←
    amendment? t p (omitCarrier r rs) (if stay then 0 else Carrier.shift r) width
  let needs ← CarrierAssignments.packets? src.size (erasedRows s.base s.rows)
    (replacedRows t.base projected t.rows) (contents m)
  let ⟨supplied,licensed⟩ ← (Carrier.supply src needs.cells).attach
  return ⟨b,original,s,t,labels,ls,old,row,projected,widthOk,dr,inactive,needs,supplied,licensed⟩

private def quiet (size : Nat) (f : Format) (ps : Array Entry) (cells : Claims) (r : Entry) :=
  DedicatedViews.skipped ps r || (noteOrigins size ps r).toOption.any fun areas =>
    !areas.isEmpty && areas.all fun a => cells.any fun (b,bytes) =>
      b.pos == a.pos && b.len == a.len && (scan f bytes r.alignment).1.isEmpty

abbrev Source.available (o : Source src) (extra : List Area) (policy : Retirement) (external : List Area) :=
  let ps := replacedRows o.t.base o.projected o.t.rows
  (o.plan extra policy external).room src ∧ (check (start src)).isOk ∧ o.labels.base ≠ o.s.base ∧
    DedicatedLabels.unmatched o.s.rows o.s.base (o.labels.file.bytes src) sectionName ∧
    ps.toList.all (quiet src.size (format (start src)) ps o.needs.cells)

theorem Source.assignment_size (o : Source src) : o.assignment.2.size = o.t.spec.stride*o.t.spec.count :=
  (substituted_size _ _ _ _ o.rowWidth (by
    rw [o.t.full]
    simpa [Nat.succ_mul,Nat.mul_comm o.t.spec.stride] using
      Nat.mul_le_mul_right o.t.spec.stride (Nat.succ_le_of_lt o.t.bounded))).trans o.t.full

theorem Source.decoded (o : Source src) :
    table (view src.size o.t.spec o.assignment.2) (start src) true =
      .ok (o.t.area,replacedRows o.t.base o.projected o.t.rows) :=
  table_substitute _ _ _ _ _ _ o.t.specRead o.t.full o.t.bounded o.rowWidth o.rowRead o.t.decoded

private theorem clean {c : Claims} {f : Format} {ps : Array Entry} {cells : Claims} {size : Nat}
    {out : ByteArray} (q : quiet size f ps cells r)
    (licensed : ∀ x ∈ cells, Reads c (fetch x.1) x.2 ∧ x.1.bytes out = x.2) :
    DedicatedViews.Clean c out size f ps r := by
  cases sk : DedicatedViews.skipped ps r
  · cases e : noteOrigins size ps r with
    | error msg => simp [quiet,sk,e,Except.toOption] at q
    | ok as =>
      simp only [quiet,sk,Bool.false_or,e,Except.toOption,Option.any_some,Bool.and_eq_true,
        Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,List.any_eq_true,beq_iff_eq] at q
      refine Or.inr ⟨as,e,q.1,?_⟩
      intro a mem
      obtain ⟨⟨b,v⟩,inside,⟨pos,len⟩,absent⟩ := q.2 a mem
      have eq : b = a := by cases b; cases a; simp_all
      subst b
      obtain ⟨actual,bytes⟩ := licensed _ inside
      rw [bytes]
      exact ⟨actual,by simpa using absent⟩
  · exact .inl sk

theorem Source.capacity (o : Source src) (ok : o.available extra policy external) :
    (o.plan extra policy external).capacity src (residual o.meaning) := by
  let p := o.plan extra policy external
  let out := emit src p.writes
  let c := p.claims src
  obtain ⟨room,formatOk,distinct,names,quietRows⟩ := ok
  have licensed : ∀ x ∈ o.needs.cells, Reads c (fetch x.1) x.2 ∧ x.1.bytes out = x.2 := by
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
  have header : (⟨0,64⟩ : Area) ∈ p.held := .head _
  have pool : o.labels.file ∈ p.held := .tail _ (.head _)
  have original := (p.from_room room).2.2 _ pool
  have h := retained room header
  have s := amendedReads room o.s (by simp [OriginalTable.scheduled,Source.plan,Source.writes])
  have assignedRow : o.assignment ∈ p.writes := .head _
  have pr := assigned room assignedRow
  change Reads c (fetch ⟨o.t.spec.pos,o.assignment.2.size⟩) o.assignment.2 at pr
  rw [o.assignment_size] at pr
  have t := entries o.t.specRead pr o.decoded
  have hdr : check (start src) = .ok () := by cases e : check (start src) <;> simp_all [Except.isOk,Except.toBool]
  have absent := DedicatedViews.absent (src := out) h hdr s t (DedicatedViews.stringTable_erased o.ls distinct)
    (original.symm ▸ retained room pool) (original.symm ▸ DedicatedLabels.unmatched_absent names)
    (fun r mem => clean (List.all_eq_true.mp quietRows r mem) licensed)
  exact ⟨room,note_answer absent (CarrierAssignments.opaqueReads h s t o.needs fun x m => (licensed x m).1)⟩

structure Result (src : ByteArray) (extra : List Area) (policy : Retirement) where
  source : Source src
  external : List Area
  available : source.available extra policy external

def Source.result (o : Source src) (ok : o.available extra policy external) : Result src extra policy :=
  ⟨o,external,ok⟩

abbrev Result.plan (r : Result src extra policy) := r.source.plan extra policy r.external
abbrev Result.out (r : Result src extra policy) := emit src r.plan.writes

theorem Result.sufficient (r : Result src extra policy) : r.plan.capacity src (residual r.source.meaning) :=
  r.source.capacity r.available

theorem Result.fresh (r : Result src extra policy) : state r.out = residual r.source.meaning :=
  (r.plan.from_capacity r.sufficient).2.1

theorem Result.extra_kept (r : Result src extra policy) (mem : a ∈ extra) : a.bytes r.out = a.bytes src :=
  (r.plan.from_room r.sufficient.1).2.2 a (by simp [Result.plan,Source.plan,mem])

theorem Result.clears (r : Result src extra policy) (h : a ∈ r.source.backings policy) :
    a.bytes r.out = blankBytes a.len := by
  have w : (a.pos,blankBytes a.len) ∈ r.plan.writes := by
    simp only [Result.plan,Source.plan,Source.writes,List.mem_cons,List.mem_eraseDups,List.mem_append,List.mem_map]
    exact .inr (.inr (.inl ⟨a,h,rfl⟩))
  simpa only [site,zero_size,Area.bytes,Area.stop] using (r.plan.from_room r.sufficient.1).2.1 _ w

def offer? (src : ByteArray) (extra : List Area) (policy : Retirement) (stay : Bool) : Option (Result src extra policy) := do
  let o ← source? src stay
  let external ← o.storage? policy
  if h : o.available extra policy external then return o.result h else none

def derive? (src : ByteArray) (extra : List Area := []) (policy : Retirement := .named) :=
  offer? src extra policy false <|> offer? src extra policy true

theorem from_source (source : source? src stay = some o) (storage : o.storage? policy = some external)
    (available : o.available extra policy external) :
    offer? src extra policy stay = some (o.result available) := by
  simp [offer?,source,storage]
  exact available

abbrev NoOffer (src : ByteArray) (extra : List Area) (policy : Retirement) (stay : Bool) :=
  ∀ o, source? src stay = some o → ∀ hs, o.storage? policy = some hs → ¬ o.available extra policy hs

theorem offer_none (absent : NoOffer src extra policy stay) : offer? src extra policy stay = none := by
  cases a : source? src stay with
  | none => simp [offer?,a]
  | some o =>
    cases b : o.storage? policy with
    | none => simp [offer?,a,b]
    | some h => simp [offer?,a,b,absent o a h b]

theorem selected_source (source : source? src stay = some o) (storage : o.storage? policy = some external)
    (available : o.available extra policy external) (prior : stay = true → NoOffer src extra policy false) :
    derive? src extra policy = some (o.result available) := by
  have yes := from_source source storage available
  cases stay
  · simp [derive?,yes]
  · simp [derive?,offer_none (prior rfl),yes]

theorem exists_of_offer (bound : offer? src extra policy stay = some result) :
    (derive? src extra policy).isSome := by
  cases stay <;> cases first : offer? src extra policy false <;> simp_all [derive?]

end SharedRealization
