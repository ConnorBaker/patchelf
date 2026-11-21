import SectionRights
import Bound
open Patchelf Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage
namespace PackageRpath.Wire

private def require (p : Prop) [Decidable p] (err : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error err

private def record {E α : Type} (r : Except E α) (why : String) : Except String {x // r = .ok x} :=
  match r with
  | .ok x => .ok ⟨x,rfl⟩
  | .error _ => .error why

private def pick (r : Option α) (why : String) : Except String {x // r = some x} :=
  match r with
  | some x => .ok ⟨x,rfl⟩
  | none => .error why

local instance : DecidableEq DynEntry := fun a b =>
  decidable_of_iff (a.tag = b.tag ∧ a.value = b.value) (by cases a; cases b; simp)

private def dynamicRows? : SectionContent → Option (Array DynEntry)
  | .dynamic rows => some rows
  | _ => none

def sourceWire (src : ByteArray) (ws : Words) : Except String (PLift (validateBytes (emit src ws) = .ok ())) := do
  let ⟨h,hh⟩ ← record (Parse.parseHeader src) "original ELF64 header"
  let e := image src h
  let ⟨di,idx⟩ ← pick e.dynamicIdx "original typed DYNAMIC owner"
  let ⟨ds,pool⟩ ← pick e.dynstr "original typed string pool"
  let ⟨dyn,rows⟩ ← pick e.dynamic "original typed dynamic rows"
  let ⟨i⟩ ← require (di < (raw src h).size) "source section index"
  let s := area (raw src h)[di]
  let ⟨fit⟩ ← require (s.pos+s.len ≤ src.size) "declared dynamic window"
  let ⟨(),old⟩ ← record (validateBytes src) "original wire validation"
  let ⟨kind⟩ ← require ((raw src h)[di].type = Layout.ShType.SHT_DYNAMIC) "dynamic section kind"
  let ⟨inside⟩ ← require (∀ w ∈ ws, s.pos ≤ w.1.pos ∧ w.1.pos+w.1.len ≤ s.pos+s.len)
    "write outside original typed DYNAMIC"
  let ⟨perm⟩ ← require (Licensed src ws (auxiliary h (raw src h))) "tag write changes metadata or unused NULL payload"
  have l := frames i kind inside perm (originalFacts hh old).2.2
  let ⟨found,hrd⟩ ← pick (dynamicRows? (localContent src ws (raw src h)[di] fit)) "projected typed DYNAMIC"
  let ⟨bounds⟩ ← require (RowBounds dyn found ds.bytes.size) "typed row shape or changed index outside named pool"
  return ⟨transport l hh i fit ds dyn found pool rows idx old bounds (by cases z : localContent src ws (raw src h)[di] fit <;> simp_all [dynamicRows?])⟩

end PackageRpath.Wire

namespace PackageRpath.Stored
open Action

/-- The original typed row supplies the current-index bound used by the selector. -/
theorem current_lt {e : ElfFile} (valid : e.IsValid) (names : e.dynstr = some table)
    (rows : e.dynamic = some dyn) (i : Fin dyn.size) (ref : dyn[i].isStringRef = true)
    (same : dyn[i].value.toNat = current) : current < table.bytes.size :=
  same ▸ valid.dynamic_wf.2 dyn table rows names i i.isLt ref

theorem belowOutput (r : Rights src [] old linkedOld) (origin : original src = .ok ⟨(),old,linkedOld,r⟩)
    (idx : finalText r.rows = some cur) (hc : cur < B) (hj : j < B) (member : j ∈ (site r).codes)
    (matchName : (site r).names j = some (w,w)) (allowed : Enabled r (plan r (geometry r) keep cur j)) :
    ∃ k < B, ∃ out, construct src w keep = .ok out ∧ out.val = emit src (plan r (geometry r) keep cur k).words := by
  obtain ⟨k,b,sel⟩ := pick_below (site r) w (fun k => decide (Enabled r (plan r (geometry r) keep cur k)))
    hc hj member matchName (decide_eq_true allowed)
  exact ⟨k,b,chosenOutput r origin idx sel⟩
end PackageRpath.Stored

namespace PackageRpath.Wire
def fromStored (src wanted : ByteArray) (keep : List Span := []) : Except String
    {out : ByteArray // ∃ p : Stored.Effect src wanted out keep,
      Stored.construct src wanted keep = .ok ⟨out,p⟩ ∧ validateBytes out = .ok ()} := do
  let ⟨⟨(),old,linked,r⟩,o⟩ ← record (Action.original src) "original package roles"
  let ⟨cur,idx⟩ ← pick (finalText r.rows) "no original path row"
  let candidate := Stored.plan r (Stored.geometry r) keep cur
  let ⟨k,selected⟩ ← pick (Stored.pick (Stored.site r) wanted cur (fun j => decide (Stored.Enabled r (candidate j))))
    "no licensed common stored path index"
  let ⟨valid⟩ ← sourceWire src (candidate k).words
  return ⟨emit src (candidate k).words,by
    obtain ⟨⟨b,m⟩,run,bytes⟩ := Stored.chosenOutput r o idx selected
    change b = emit src (candidate k).words at bytes
    subst b
    exact ⟨m,run,valid⟩⟩
end PackageRpath.Wire
#print axioms PackageRpath.Wire.fromStored
#print axioms PackageRpath.Stored.belowOutput

namespace PackageRpath.Wire
open Action Stored Research.ProductionInsertion

/-- Evidence for a concrete source schedule consists only of source byte and row observations. -/
structure Forecast (src : ByteArray) (ws : Words) (h : ElfHeader) (i : Nat) (ib : i < (raw src h).size)
    (fit : (area (raw src h)[i]).pos + (area (raw src h)[i]).len ≤ src.size)
    (dyn : Array DynEntry) (k : Nat) where
  inside : ∀ w ∈ ws, (area (raw src h)[i]).pos ≤ w.1.pos ∧
    w.1.pos+w.1.len ≤ (area (raw src h)[i]).pos+(area (raw src h)[i]).len
  permission : Licensed src ws (auxiliary h (raw src h))
  next : Array DynEntry
  projection : localContent src ws (raw src h)[i] fit = .dynamic next
  size : next.size = dyn.size
  nulls : ∀ j (h : j < next.size), next[j].tag = DynTag.null ↔ (dyn[j]'(by have := size; omega)).tag = DynTag.null
  refs : ∀ j (h : j < next.size), next[j].isStringRef = (dyn[j]'(by have := size; omega)).isStringRef
  codes : ∀ j (h : j < next.size), next[j].isStringRef = true →
    next[j].value = (dyn[j]'(by have := size; omega)).value ∨ next[j].value.toNat = k

theorem validatedStored (r : Rights src [] old linkedOld) (origin : original src = .ok ⟨(),old,linkedOld,r⟩)
    (idx : finalText r.rows = some cur)
    (h : ElfHeader) (hdr : Parse.parseHeader src = .ok h) (d : Nat) (db : d < (raw src h).size)
    (kind : (raw src h)[d].type = Layout.ShType.SHT_DYNAMIC)
    (fit : (area (raw src h)[d]).pos+(area (raw src h)[d]).len ≤ src.size)
    (pool : (image src h).dynstr = some ds) (rows : (image src h).dynamic = some dyn)
    (owner : (image src h).dynamicIdx = some d) (originalWire : validateBytes src = .ok ())
    (typedRow : Fin dyn.size) (ref : dyn[typedRow].isStringRef = true) (code : dyn[typedRow].value.toNat = cur)
    (small : j < ds.bytes.size) (member : j ∈ (site r).codes) (matchName : (site r).names j = some (w,w))
    (eligible : Enabled r (plan r (geometry r) keep cur j))
    (coverage : ∀ k < ds.bytes.size,
      Stored.pick (site r) w cur (fun n => decide (Enabled r (plan r (geometry r) keep cur n))) = some k →
      Forecast src (plan r (geometry r) keep cur k).words h d db fit dyn k) :
    ∃ out, Stored.construct src w keep = .ok out ∧ validateBytes out.val = .ok () := by
  have facts := originalFacts hdr originalWire
  have hc := current_lt facts.1 pool rows typedRow ref code
  obtain ⟨k,b,sel⟩ := pick_below (site r) w (fun k => decide (Enabled r (plan r (geometry r) keep cur k)))
    hc small member matchName (decide_eq_true eligible)
  obtain ⟨out,ran,bytes⟩ := chosenOutput r origin idx sel
  let p := coverage k b sel
  have license := frames db kind p.inside p.permission facts.2.2
  have bounds : RowBounds dyn p.next ds.bytes.size :=
    ⟨p.size,p.nulls,p.refs,by intro j hj ref; rcases p.codes j hj ref with same | changed; exact .inl same; exact .inr (changed.symm ▸ b)⟩
  exact ⟨out,ran,bytes ▸ transport license hdr db fit ds dyn p.next pool rows owner originalWire bounds p.projection⟩

end PackageRpath.Wire
#print axioms PackageRpath.Wire.validatedStored
