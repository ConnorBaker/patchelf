import Patchelf.Elf.ClassPlacement
import Patchelf.Elf.StoredNeeded
namespace Patchelf.Elf.ClassView.DirectRelocations
open Patchelf.Elf
abbrev Rows := Array (Nat × Nat)

def roles : List (Nat × Nat) := [(7,8),(17,18),(23,2),(36,35)]
def tags : List Nat := [7,8,17,18,23,2,36,35,20,37,9,19,0x6ffffff9,0x6ffffffa]
def coord (rows : Rows) (tag : Nat) : Except String (Option Nat) :=
  match rows.filter (·.1 == tag) with
  | #[] => pure none
  | #[(_,x)] => pure (some x)
  | _ => throw "ambiguous runtime relocation coordinate"
def required (rows : Rows) (tag : Nat) : Except String Nat := do
  let some x ← coord rows tag | throw "missing runtime relocation coordinate"
  return x

abbrev Observer := Format → Nat → RelocationTable → Array InitialWord → RelocationTable × Bool
def sample : Observer := fun f a t _ => (t,t.records.isEmpty || a % f.word == 0)

/-- The nonempty wire spans the original positive-size REL/RELA/PLT/RELR
    roles actually select. Absent roles require no backing resource. -/
def Selected (rows : Rows) (addr size : Nat) :=
  ∃ p ∈ roles, coord rows p.1 = .ok (some addr) ∧ required rows p.2 = .ok size ∧ size ≠ 0

private theorem loop_congr {xs : List α} {b : β} {f g : α → β → Except String (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ z, f x z = g x z) : forIn xs b f = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,h x (by simp)]
    cases g x b with
    | error _ => rfl
    | ok r =>
      cases r with
      | done => rfl
      | yield z => exact ih (fun u hu => h u (by simp [hu]))

private def term (v : View) (bs : ByteArray) (rs : Rows) (obs : Observer) (p : Nat × Nat)
    (acc : Array (RelocationTable × Bool)) : Except String (ForInStep (Array (RelocationTable × Bool))) := do
  let f := v.format
  let (tag,lenTag) := p
  let some addr ← coord rs tag | return .yield acc
  let size ← required rs lenTag
  let kind ← if tag == 23 then required rs 20 else pure tag
  need (tag != 23 || kind == 7 || kind == 17) "unknown PLT relocation encoding"
  -- RELR packs an address or a bitmap into one word. REL has two words
  -- and RELA also carries its explicit addend.
  let stride := f.word * (if kind == 36 then 1 else if kind == 7 then 3 else 2)
  let entry ← coord rs (if kind == 36 then 37 else if kind == 7 then 9 else 19)
  let count ← if tag == 23 || tag == 36 then pure none else coord rs (if kind == 7 then 0x6ffffff9 else 0x6ffffffa)
  need (entry.all (· == stride) && size % stride == 0 && count.all (· ≤ size/stride))
    "invalid runtime relocation extent"
  let records ← if size == 0 then pure ByteArray.empty else v.runtimeBytes none bs addr size
  if kind == 36 then
    need (entry == some f.word && (size == 0 || f.read records 0 f.word % 2 == 0))
      "RELR needs a native word entry size and an initial address"
  return .yield (acc.push (obs f addr ⟨tag,kind,entry,count,records,#[]⟩ #[]))

private theorem observe_terms (v : View) (bs : ByteArray) (rs : Rows) (obs : Observer) :
    v.observeRelocationRows bs none rs obs = forIn roles #[] (term v bs rs obs) := by
  unfold View.observeRelocationRows
  simp (config := {iota := false}) only [bind_pure]
  apply loop_congr
  intro p _ acc
  obtain ⟨tag,len⟩ := p
  have noSites (f : Format) (k : Nat) (r : ByteArray) : relativeSites f none bs k r = pure #[] := rfl
  dsimp (config := {iota := false}) only [term,required,coord]
  simp (config := {iota := false}) only [noSites,pure_bind,Array.map_empty]
  rfl

theorem observe_eq (v : View) (src dst : ByteArray) (r s : Rows) (obs : Observer)
    (coords : ∀ k ∈ tags, coord r k = coord s k)
    (bytes : ∀ a n, Selected r a n → v.runtimeBytes none src a n = v.runtimeBytes none dst a n) :
    v.observeRelocationRows src none r obs = v.observeRelocationRows dst none s obs := by
  rw [observe_terms,observe_terms]
  apply loop_congr
  intro p hp acc
  obtain ⟨tag,len⟩ := p
  have mem : (tag,len) ∈ roles := hp
  have h1 : tag ∈ tags := by simp [roles] at mem; rcases mem with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have h2 : len ∈ tags := by simp [roles] at mem; rcases mem with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have extras (k : Nat) : (if k == 36 then 37 else if k == 7 then 9 else 19) ∈ tags := by
    split <;> first | decide | split <;> decide
  have counts (k : Nat) : (if k == 7 then 0x6ffffff9 else 0x6ffffffa) ∈ tags := by split <;> decide
  have req (k) (mem : k ∈ tags) : required s k = required r k := by simp only [required,coords k mem]
  simp only [term,← coords _ h1,req _ h2,req 20 (by decide),← coords _ (extras _),← coords _ (counts _)]
  cases ha : coord r tag with
  | error e => rfl
  | ok a =>
    cases a with
    | none => rfl
    | some a =>
      cases hn : required r len with
      | error e => rfl
      | ok n =>
        by_cases nz : n = 0
        · simp [nz,bind,Except.bind]
        · simp only [bind,Except.bind]
          rw [bytes a n ⟨(tag,len),mem,ha,hn,nz⟩]

/-- Finite original file spans carrying selected nonempty wire records. -/
def supports (v : View) (src : ByteArray) (r : Rows) : List Span :=
  roles.filterMap fun p => do
    let a ← (coord r p.1).toOption.join
    let n ← (required r p.2).toOption
    guard (n != 0)
    (v.backing src a n).toOption

theorem framed_bytes (v : View) (src : ByteArray) (ws : StoredNeeded.Words) (r : Rows)
    (license : StoredNeeded.Licensed src ws (supports v src r))
    (back : ∀ a n, v.backing (StoredNeeded.emit src ws) a n = v.backing src a n) :
    ∀ a n, Selected r a n → v.runtimeBytes none src a n = v.runtimeBytes none (StoredNeeded.emit src ws) a n := by
  intro a n h
  obtain ⟨p,mem,addr,size,nz⟩ := h
  unfold View.runtimeBytes View.runtimeOrigin
  simp only [back]
  cases hr : v.backing src a n with
  | error why => rfl
  | ok span =>
    have member : span ∈ supports v src r := by
      apply List.mem_filterMap.mpr
      exact ⟨p,mem,by simp [addr,size,nz,hr,Except.toOption,guard]⟩
    exact congrArg Except.ok (StoredNeeded.emit_read license member).symm

theorem direct (v : View) (src : ByteArray) (extent : Span) (r : Rows)
    (header : view src = .ok v) (pages : v.i386Pages src = none)
    (ext : v.dynamicExtents src v.pht.pos = #[extent]) (length : extent.len ≠ 0)
    (active : v.activeRuntimeRows src extent.pos extent.len none = .ok r)
    (seen : v.observeRelocationRows src none r sample = .ok tables) :
    relocationViews src View.i386ProgramRoles sample = .ok (v.format,[tables]) := by
  have rd : v.readDynamicExtent src none #[extent] "ambiguous runtime DYNAMIC" = .ok (extent.pos,r) := by
    change (do return (extent.pos, ← v.activeRuntimeRows src extent.pos extent.len none)) = _
    rw [active]
    rfl
  unfold relocationViews
  simp [header,pages,ext,length,rd,seen,bind,Except.bind,pure,Except.pure]

private theorem alignSelf (xs : Array (RelocationTable × Bool)) :
    (xs.zip xs).all (fun (s,t) => !s.2 || t.2) = true := by
  rw [Array.all_eq_true]
  intro i h
  change (!((xs.zip xs)[i]).1.2 || ((xs.zip xs)[i]).2.2) = true
  simp only [Array.getElem_zip, Bool.not_or_self]

deriving instance ReflBEq for ByteArray
deriving instance ReflBEq for Format
deriving instance ReflBEq for RelocationTable

theorem retain_eq_sample {src dst : ByteArray} (f : Format) (tables : Array (RelocationTable × Bool))
    (old : relocationViews src View.i386ProgramRoles sample = .ok (f,[tables]))
    (new : relocationViews dst View.i386ProgramRoles sample = .ok (f,[tables])) :
    retainRuntimeRelocations src dst = .ok () := by
  unfold retainRuntimeRelocations
  change (if (src == dst) then _ else _) = _
  by_cases same : (src == dst) = true
  · simp [same,pure,Except.pure]
  · simp only [if_neg same]
    change (do
      let (sf,old) ← relocationViews src View.i386ProgramRoles sample
      let (tf,new) ← relocationViews dst View.i386ProgramRoles sample
      need (sf == tf && old.map (fun (r : Array (RelocationTable × Bool)) => r.map Prod.fst) ==
        new.map (fun (r : Array (RelocationTable × Bool)) => r.map Prod.fst)) "path edit changes runtime relocations"
      need ((old.zip new).all fun (xs,ys) => (xs.zip ys).all fun (s,t) => !s.2 || t.2)
        "path edit misaligns a runtime relocation table") = _
    simp [old,new,need,bind,Except.bind,pure,Except.pure]
    simpa using alignSelf tables
end Patchelf.Elf.ClassView.DirectRelocations
