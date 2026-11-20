import CacheVirtualRead
import RolePool
import RoleAcquisition
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
open VersionSupport.PoolRecords Patchelf.Research.Soname
namespace CacheRoles

private def forMembers (xs : List α) {p : α → Prop} (test : (x : α) → Except String (PLift (p x))) :
    Except String (PLift (∀ x ∈ xs, p x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::xs =>
    let ⟨head⟩ ← test x
    let ⟨tail⟩ ← forMembers xs test
    return ⟨by simpa only [List.forall_mem_cons] using And.intro head tail⟩

abbrev SameRecord (a b : Image) :=
  (va : Nat) → Except String {raw // a.read va 16 = .ok raw ∧ b.read va 16 = .ok raw}

private def backedAt (a b : Image) (base : b.base = a.base) (read : SameRecord a b) (s : Span) :
    Except String (PLift (Backed a b s)) := do
  let ⟨pos⟩ ← demand (a.base ≤ s.pos) "VERNEED span precedes root"
  let ⟨align⟩ ← demand (s.pos % 4 = 0) "unaligned VERNEED span"
  let ⟨fits⟩ ← demand (s.pos+16 ≤ 256^b.view.format.word) "VERNEED span exceeds address width"
  let ⟨_,left,right⟩ ← read s.pos
  have loc : translate a b s.pos = s.pos := by unfold translate; rw [base]; omega
  return ⟨by simpa only [Backed,loc] using And.intro pos (And.intro align (And.intro fits (right.trans left.symm)))⟩

private def nameAt (a b : Image) (va field : Nat) : Except String (PLift (NamesAt a b va field)) := do
  let ⟨raw,found⟩ ← marked (a.read va 16)
  let i := a.view.format.read raw field 4
  let opt := a.pool.lookup i
  match hit : opt with
  | none => throw "invalid original version name"
  | some text =>
    let ⟨matchName⟩ ← demand ((b.pool.lookup i).map ByteArray.data = some text.data) "changed version name"
    return ⟨by
      intro cell hc name hn
      have eq := Except.ok.inj (hc.symm.trans found)
      subst cell
      change a.pool.lookup i = some name at hn
      change a.pool.lookup i = some text at hit
      have := Option.some.inj (hit.symm.trans hn)
      subst name
      cases bnext : b.pool.lookup i <;> simp_all [ByteArray.ext_iff]⟩

def keepChain (a b : Image) (r t : PathNameRole) (left : a = image a.view a.bytes r a.base)
    (right : b = image b.view b.bytes t b.base) (oldRoot : Root r a.base) (newRoot : Root t b.base)
    (fmt : b.view.format = a.view.format) (base : b.base = a.base) (size : a.bytes.size ≤ b.bytes.size)
    (read : SameRecord a b) :
    Except String {d // PathVersionNeeds.role a.bytes a.view r = .ok d ∧ PathVersionNeeds.role b.bytes b.view t = .ok d} := do
  let ⟨entries,seen⟩ ← marked (readDemandChain a.view a.bytes a.pages a.pool a.base)
  let ⟨frame⟩ ← forMembers entries (p := ValidEntry a b) fun e => do
    let ⟨spans⟩ ← forMembers e.reads (backedAt a b base read)
    let ⟨file⟩ ← nameAt a b e.address 4
    let ⟨names⟩ ← forMembers e.reads.tail (fun span => nameAt a b span.pos 8)
    return ⟨spans,file,names⟩
  let demands := entries.map fun e => PathVersionNeeds.demand e.provider e.requirement
  have original : PathVersionNeeds.role a.bytes a.view r = .ok demands := by
    have pages := congrArg Image.pages left
    have pool := congrArg Image.pool left
    simp only [image] at pages pool
    rw [pages,pool] at seen
    unfold PathVersionNeeds.role demandRows
    rw [oldRoot]
    exact congrArg (fun z : Except String (List DemandEntry) => do
      return (← z).map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement) seen
  return ⟨demands,original,(role_ok a b r t left right oldRoot newRoot fmt size seen frame).trans original⟩
end CacheRoles
#print axioms CacheRoles.keepChain

namespace CacheRoles
abbrev ShareRecord (src : ByteArray) (ws : Words) (old new : View) (r t : PathNameRole) :=
  (a : Nat) → Except String {raw //
    old.runtimeBytes (some r.layers) src a 16 = .ok raw ∧
    new.runtimeBytes (some t.layers) (emit src ws) a 16 = .ok raw}

def keepNeedWith (src : ByteArray) (ws : Words) (old new : View) (r t : PathNameRole)
    (check : ShareRecord src ws old new r t) :
    Except String {d // PathVersionNeeds.role src old r = .ok d ∧ PathVersionNeeds.role (emit src ws) new t = .ok d} := do
  let olds := r.rows.filter (·.1 == 0x6ffffffe)
  let next := t.rows.filter (·.1 == 0x6ffffffe)
  let ⟨same⟩ ← demand (next = olds) "changed runtime VERNEED selector"
  if h : olds = #[] then
    have ho : r.rows.filter (·.1 == 0x6ffffffe) = #[] := h
    have hn : t.rows.filter (·.1 == 0x6ffffffe) = #[] := same.trans h
    return ⟨[],by unfold PathVersionNeeds.role demandRows; rw [ho]; rfl,
      by unfold PathVersionNeeds.role demandRows; rw [hn]; rfl⟩
  match olds[0]? with
  | none => throw "missing VERNEED selector"
  | some (_,root) =>
    let ⟨elected⟩ ← demand (olds = #[(0x6ffffffe,root)]) "multiple VERNEED selectors"
    let ⟨format⟩ ← demand (new.format.wide = old.format.wide ∧ new.format.msb = old.format.msb)
      "changed format"
    have fmt : new.format = old.format := by
      have eq (a b : Format) (p : a.wide = b.wide ∧ a.msb = b.msb) : a = b := by
        cases a; cases b; simp_all
      exact eq _ _ format
    keepChain (image old src r root) (image new (emit src ws) t root) r t rfl rfl elected
      (same.trans elected) fmt rfl (by simp [image]) check
end CacheRoles
#print axioms CacheRoles.keepNeedWith
namespace CacheRoles
def keepNeed (src : ByteArray) (ws : Words) (old new : View) (r t : PathNameRole) :=
  keepNeedWith src ws old new r t (fun va => sharedRead src ws old new r.layers t.layers va 16)
end CacheRoles
#print axioms CacheRoles.keepNeed
