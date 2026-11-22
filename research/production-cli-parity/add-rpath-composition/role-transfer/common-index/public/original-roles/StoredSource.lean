import Source
import DirectRetention
open Patchelf Elf ClassView MappedPathSet StoredNeeded CLI
namespace RoleAppend
def goalsFor (s : PathNameSource) (arg : ByteArray) :=
  ((s.linked.toList ++ s.worlds.flatMap Prod.snd).map (request arg)).toArray

/-- The complete occurrence list keeps its order, including repeated layouts. -/
def rolesOf (s : PathNameSource) := s.linked.toList ++ s.worlds.flatMap Prod.snd

def Reading (src out arg : ByteArray) (s : PathNameSource) (fmt : Format) (code : Nat)
    (entry : PathNameRole × Nat) : Prop :=
  ∃ field pool, coordinates src s entry.2 entry.1 = .ok (field,pool) ∧
    field.bytes out = encode fmt field.len code ∧ StoredNeeded.index fmt (field.bytes out) = code ∧ pool.bytes out = pool.bytes src ∧
    pool.bytes src = entry.1.pool ∧ (StringTable.mk (pool.bytes out)).lookup code = some (request arg entry.1)

structure Receipt (src arg out : ByteArray) where
  source : PathNameSource
  elected : pathNameSource src = .ok (some source)
  plan : Plan
  prepared : prepare src source 29 true arg.isEmpty = .ok plan
  code : Nat
  words : Words
  emitted : out = emit src words
  stored : MappedPathSet.stored src source 29 arg (goals := goalsFor source arg) = .ok out
  kept : RetainedDirect.Kept src out
  perRole : ∀ e ∈ (rolesOf source).zipIdx, Reading src out arg source plan.format code e
  objects : ∃ areas, objectProtectionAt src source (pure (words.map Prod.fst)) = .ok areas ∧
    ∀ area ∈ areas, area.bytes out = area.bytes src

-- Same dependent traversal as NonemptyObjects.allOf, specializing the predicate here.
private def readings (xs : List α) (P : α → Prop) (get : (x : α) → Except String (PLift (P x))) :
    Except String (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::rest =>
    let ⟨h⟩ ← get x
    let ⟨t⟩ ← readings rest P get
    return ⟨by intro a mem; rcases List.mem_cons.mp mem with rfl | m; exact h; exact t a m⟩

/-- Only original reads and the finite proposed assignments enter this qualification. -/
def fromOriginal (src arg : ByteArray) : Except String ((out : ByteArray) × Receipt src arg out) := do
  let ⟨elected,he⟩ ← marked (pathNameSource src)
  let some s := elected | throw "missing original ADD roles"
  let ⟨p,hp⟩ ← marked (prepare src s 29 true arg.isEmpty)
  let goals := goalsFor s arg
  let roles := rolesOf s
  need (roles.all (fun r => (paths r.strings).size == 1 &&
    (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.isSome)) "requires one readable path per role"
  let result ← qualify src arg p goals s
  let q := result.2
  let out := emit src q.words
  let ⟨allReads⟩ ← readings roles.zipIdx (Reading src out arg s p.format q.code) fun (r,k) => do
    let ⟨area,siteAt⟩ ← atRole q k r
    return ⟨by
      obtain ⟨field,site,h,num,whereAt,fr,before,named⟩ := siteAt
      have mem : site ∈ p.sites.toList := by simpa using (Array.mem_of_getElem? num)
      obtain rfl := whereAt
      have word := q.assigns site mem
      exact ⟨_,area,h,word,(congrArg (StoredNeeded.index p.format) word).trans
        (StoredNeeded.index_encode (q.bounded site mem)),q.keepsPool area fr,before,named⟩⟩
  if h : goals.size = p.sites.size then
    let ⟨f,hf⟩ ← marked (identify src)
    let ⟨v,hv⟩ ← marked (view src)
    if m : Licensed src q.words (DormantFrame.footprint src f) then
      let ⟨kept⟩ ← RetainedDirect.original src q.words v hv
        ((DormantFrame.view_emit_footprint _ _ _ hf m).trans hv)
      return ⟨out,s,he,p,hp,q.code,q.words,rfl,by rw [stored_fromOriginal q hp h,kept.1];rfl,kept,allReads,⟨_,q.origins,q.retains⟩⟩
    else throw "changed original file selectors"
  else throw "missing original per-role target"
end RoleAppend
