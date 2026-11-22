import Patchelf.Elf.PathSymbolNames

open Patchelf.Elf Patchelf.Elf.ClassView
namespace InitCalls
abbrev E := Except String
abbrev Rows := Array (Nat × Nat)
/-- A direct DSO-relative entry or an address at which the loader installs a pointer. -/
inductive Entry where | direct (va : Nat) | slot (va : Nat)
  deriving BEq, Repr
structure Calls (α : Type) where
  init : List α
  fini : List α
  deriving BEq, Repr

def Calls.traverse (c : Calls α) (f : α → E β) : E (Calls β) := do
  return ⟨← c.init.mapM f, ← c.fini.mapM f⟩

def entries (rs : Rows) (size : Nat) : E (Calls Entry) := do
  let direct := fun tag => (rs.filter (·.1 == tag)).toList
  let one : Nat → E (List Entry) := fun tag => do
    let ds := direct tag
    need (ds.length ≤ 1) "ambiguous direct call"
    return ds.map fun (_,a) => Entry.direct a
  let array : Nat → Nat → E (List Entry) := fun tag sz => do
    if (direct tag).isEmpty && (direct sz).isEmpty then return []
    let a ← dynamicValue rs tag "call array" ""
    let n ← dynamicValue rs sz "call array size" ""
    need (n%8==0 && n≤size && n/8<2^32 && a+n≤2^64 && (n==0 || a%8==0)) "unsupported call array extent"
    return (List.range (n/8)).map fun i => Entry.slot (a+8*i)
  return ⟨(← one 12) ++ (← array 25 27), (← array 26 28).reverse ++ (← one 13)⟩

/-- Each admitted relocation installs load bias plus one ELF64 addend. -/
def assignments (src : ByteArray) (v : View) (r : PathNameRole) : E (Array (Nat × Nat)) := do
  need (r.rows.all (fun x => ([1,4,5,6,7,8,9,10,11,12,13,14,15,25,26,27,28,29,30,0x6ffffef5,0x6ffffff9,0x6ffffffb] : List Nat).contains x.1)) "outside supported RELA DYNAMIC tags"
  let ts ← v.observeRelocationRows src (some r.layers) r.rows (fun _ base t _ => (base,t.records)) false
  let mut ws := #[]
  for (base,t) in ts do
    for i in [:t.size/24] do
      let a := v.format.read t (i*24) 8
      need (v.format.read t (i*24+8) 8 == 1027 && a%8==0 && a+8≤2^64) "requires aligned AArch64 RELATIVE"
      need (a+8≤r.extent.pos || r.extent.pos+r.extent.len≤a) "relocation changes active DYNAMIC backing"
      need (a+8≤base || base+t.size≤a) "self-modifying RELA table"
      ws := ws.push (a,v.format.read t (i*24+16) 8)
  return ws

def resolve (ws : Array (Nat × Nat)) : Entry → E Nat
  | .direct a => .ok a
  | .slot a => dynamicValue ws a "RELATIVE call-slot assignment" ""

def readEntry (src : ByteArray) (v : View) (r : PathNameRole) (ws : Rows) (e : Entry) : E Nat := do
  if let .slot a := e then let _ ← v.runtimeBytes (some r.layers) src a 8
  resolve ws e

def observeRole (src : ByteArray) (v : View) (r : PathNameRole) : E (Calls Nat) := do
  let c ← entries r.rows src.size
  let ws ← assignments src v r
  c.traverse (readEntry src v r ws)

def Calls.map (c : Calls α) (f : α → β) : Calls β := ⟨c.init.map f, c.fini.map f⟩

theorem Calls.map_map (c : Calls α) (f : α → β) (g : β → γ) :
    (c.map f).map g = c.map (g ∘ f) := by simp [map]

/-- Calibrate the selected PCs to the caller's actions and run each phase in order. -/
def Calls.run (c : Calls α) (act : σ → α → σ) (opened closed : σ) : σ × σ :=
  (c.init.foldl act opened, c.fini.foldl act closed)

theorem Calls.run_map (c : Calls α) (f : α → β) (act : σ → β → σ) (i j : σ) :
    (c.map f).run act i j = c.run (fun s a => act s (f a)) i j := by simp [run,map,List.foldl_map]

private theorem covered (xs : List α) (f : α → E β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- The original DYNAMIC plan and original relocation records determine each callback.
    Every array slot must be backed and have exactly one matching relative assignment. -/
theorem fromRows {src : ByteArray} {v : View} {r : PathNameRole} {c : Calls Entry} {ws : Rows} (target : Entry → Nat)
    (plan : entries r.rows src.size = .ok c) (rela : assignments src v r = .ok ws)
    (sites : ∀ e ∈ c.init ++ c.fini, match e with
      | .direct a => target e = a
      | .slot a => (∃ bytes, v.runtimeBytes (some r.layers) src a 8 = .ok bytes) ∧
        ws.filter (fun row => row.1 == a) = #[(a,target e)]) :
    observeRole src v r = .ok (c.map target) := by
  have hits : ∀ e ∈ c.init ++ c.fini, readEntry src v r ws e = .ok (target e) := by
    intro e he
    specialize sites e he
    cases e with
    | direct a => rw [sites]; rfl
    | slot a =>
      obtain ⟨⟨_,hb⟩,hw⟩ := sites
      unfold readEntry
      simp only [hb, pure, bind, Except.bind]
      change dynamicValue ws a "RELATIVE call-slot assignment" "" = _
      unfold dynamicValue
      rw [hw]
      rfl
  simp only [observeRole, plan, rela, bind, Except.bind, Calls.traverse, Calls.map,
    covered c.init _ target (fun e he => hits e (List.mem_append_left _ he)),
    covered c.fini _ target (fun e he => hits e (List.mem_append_right _ he))]
  rfl

def observe (src : ByteArray) : E (List (Nat × List (Calls Nat))) := do
  let some s ← pathNameSource src | throw "requires AArch64 little-endian ET_DYN"
  need (!s.worlds.isEmpty && s.worlds.all (fun (_,rs) => !rs.isEmpty)) "missing DYNAMIC world"
  s.worlds.mapM fun (page,rs) => do return (page,← rs.mapM (observeRole src s.view))

end InitCalls
