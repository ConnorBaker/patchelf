import SectionRights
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
  let ⟨relation⟩ ← require (found = dyn.map retag)
    "planned source tag assignments differ from typed row action"
  return ⟨transport l hh i fit ds dyn pool rows idx old (by cases z : localContent src ws (raw src h)[di] fit <;> simp_all [dynamicRows?])⟩

def fromOriginal (src wanted : ByteArray) : Except String
    {out : ByteArray // ∃ p : Action.Meaning src wanted out,
      Action.construct src wanted = .ok ⟨out,p⟩ ∧ validateBytes out = .ok ()} := do
  let ⟨⟨(),old,r⟩,o⟩ ← record (Action.original src) "original package roles"
  let ws := Action.tagWords r.head r.rows
  let ⟨last⟩ ← require (finalText old.toList = some wanted) "original last path"
  let ⟨l⟩ ← require (Licensed src ws (Action.support r)) "original package permission"
  let ⟨_,pp⟩ ← pick (prefix? src ws (Action.support r) r.head (r.rows.map promote)) "source tag fields"
  let ⟨valid⟩ ← sourceWire src ws
  let q : Action.Resources src wanted := ⟨old,r,o,last,l,by rw [pp];rfl⟩
  return ⟨emit src ws,by
    obtain ⟨out,run,bytes⟩ := Action.fromOriginal q
    obtain ⟨b,m⟩ := out
    change b = emit src ws at bytes
    subst b
    exact ⟨m,run,valid⟩⟩

end PackageRpath.Wire
#print axioms PackageRpath.Wire.fromOriginal

namespace PackageRpath.Wire
/-- Every premise reads the original or the projected bytes of its DYNAMIC payload. -/
theorem validatedOriginal (q : Action.Resources src wanted)
    (h : ElfHeader) (hdr : Parse.parseHeader src = .ok h)
    (di : Nat) (i : di < (raw src h).size) (ds dyn)
    (pool : (image src h).dynstr = some ds) (rows : (image src h).dynamic = some dyn)
    (idx : (image src h).dynamicIdx = some di) (old : validateBytes src = .ok ())
    (fit : (area (raw src h)[di]).pos+(area (raw src h)[di]).len ≤ src.size)
    (kind : (raw src h)[di].type = Layout.ShType.SHT_DYNAMIC)
    (inside : ∀ w ∈ Action.tagWords q.r.head q.r.rows, (area (raw src h)[di]).pos ≤ w.1.pos ∧
      w.1.pos+w.1.len ≤ (area (raw src h)[di]).pos+(area (raw src h)[di]).len)
    (perm : Licensed src (Action.tagWords q.r.head q.r.rows) (auxiliary h (raw src h)))
    (localRows : localContent src (Action.tagWords q.r.head q.r.rows) (raw src h)[di] fit = .dynamic (dyn.map retag)) :
    ∃ out, Action.construct src wanted = .ok out ∧ validateBytes out.val = .ok () := by
  obtain ⟨out,run,bytes⟩ := Action.fromOriginal q
  have l := frames i kind inside perm (originalFacts hdr old).2.2
  exact ⟨out,run,bytes ▸ transport l hdr i fit ds dyn pool rows idx old localRows⟩
end PackageRpath.Wire
#print axioms PackageRpath.Wire.validatedOriginal
