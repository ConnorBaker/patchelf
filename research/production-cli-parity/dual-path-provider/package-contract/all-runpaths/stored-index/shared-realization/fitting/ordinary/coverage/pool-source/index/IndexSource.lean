import AppendIndex
import PrepFootprint
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace PoolIndex

/-- Predict the needed view and ordered providers from original roles and relocated
program headers. Reopening the complete name source is a separate obligation. -/
def predict (s : Start src raw force) : E PathNameSource := do
  let m := s.plan.model src s.source.view.format
  let worlds ← phtWorlds m.v m.ph .both
  let original := s.source
  let change := fun (r : PathNameRole) =>
    {r with rows := r.rows.map (changes s.plan raw), pool := copied s.plan raw}
  need (keys worlds == original.worlds.map fun (page,rs) => (page,rs.map (·.phtOrigin))) "changed ordered PHT coverage"
  let mapped := worlds.zipWith (fun (page,ls,_) (_,rs) =>
    (page,rs.map fun r => {change r with layers := ls})) original.worlds
  return {original with view := m.v, linked := original.linked.map change, worlds := mapped}

abbrev modeTag (force : Bool) := if force then 15 else 29
abbrev sitesOf (p : MappedPathSet.Plan) (n : Nat) := reset p.sites n
abbrev writes (p : MappedPathSet.Plan) (n : Nat) :=
  PathIndex.words p.format (picked (sitesOf p n) n) ++ p.fixed

structure Second (s : Start src raw force) where
  fresh : PathNameSource
  forecast : predict s=.ok fresh
  next : MappedPathSet.Plan
  computed : prepareAt (sparseInput src s.plan.words) fresh (modeTag force) true false [] [] (some raw)=.ok next
  head : PathIndex
  headAt : (sitesOf next s.plan.base.pool.size)[0]?=some head
  headOld : head.old=s.plan.base.pool.size
  members : ∀ r ∈ next.sites, Common r s.plan.base.pool raw
  width : ∀ r ∈ sitesOf next s.plan.base.pool.size, s.plan.base.pool.size < 256^r.field.len
  license : LicensedAfter src s.plan.words (writes next s.plan.base.pool.size) next.reads

def enroll (s : Start src raw force) : E (Second s) := do
  let ⟨fresh,forecast⟩ ← getRead (predict s)
  let ⟨p,computed⟩ ← getRead (prepareAt (sparseInput src s.plan.words) fresh (modeTag force) true false [] [] (some raw))
  let n := s.plan.base.pool.size
  let ⟨some head,atHead⟩ ← getRead (pure ((sitesOf p n)[0]?) : E _) | throw "no proposed path index"
  have at0 : (sitesOf p n)[0]?=some head := Except.ok.inj atHead
  let ⟨shape⟩ ← demand (p.sites.all (fun r => decide (Common r s.plan.base.pool raw))=true) "original role windows"
  let ⟨wide⟩ ← demand ((sitesOf p n).all (fun r => decide (n < 256^r.field.len))=true) "index cannot be represented"
  let ⟨license⟩ ← demand (LicensedAfter src s.plan.words (writes p n) p.reads) "conflicting original second assignment"
  have initial : head.old=n := by
    obtain ⟨r,_,e⟩ := Array.mem_map.mp (Array.mem_of_getElem? at0)
    exact e ▸ rfl
  return ⟨fresh,forecast,p,computed,head,at0,initial,
    fun r hr => of_decide_eq_true (Array.all_eq_true'.mp shape r hr),
    fun r hr => of_decide_eq_true (Array.all_eq_true'.mp wide r hr),license⟩

variable {s : Start src raw force} (q : Second s)

def Second.result := emit (image s.plan src) (writes q.next s.plan.base.pool.size)

theorem Second.prepared :
    prepare (image s.plan src) q.fresh (modeTag force) true false (counted := some raw)=.ok q.next := by
  simpa only [sparse_eq,actualPrepare] using q.computed

theorem Second.preparedFor {actual : PathNameSource} (h : footprint actual=footprint q.fresh) :
    prepare (image s.plan src) actual (modeTag force) true false (counted := some raw)=.ok q.next := by
  rw [←actualPrepare,←prepare_foot (s := actual),h,prepare_foot,actualPrepare]
  exact q.prepared

theorem Second.assigned :
    assignPathIndices q.next.format (image s.plan src) (visible raw) (sitesOf q.next s.plan.base.pool.size)
      q.head.field q.head.old (fun _ => true) q.next.fixed q.next.reads =
      .ok (some (q.result,s.plan.base.pool.size)) := by
  rw [assignPathIndices_useful (resources q.members q.license),q.headOld]
  simp only [picked,index]; rfl

theorem Second.encoded (r : PathIndex) (hr : r ∈ sitesOf q.next s.plan.base.pool.size) :
    StoredNeeded.index q.next.format (r.field.bytes q.result)=s.plan.base.pool.size := by
  have kept := @assignPathIndices_word _ _ _ _ (fun _ => true) _ _ _ #[]
    r s.plan.base.pool.size (resources q.members q.license) (List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr hr,rfl⟩)
  rw [show r.field.bytes q.result = _ from kept]
  exact index_encode (q.width r hr)

theorem Second.referent (r : PathIndex) (hr : r ∈ sitesOf q.next s.plan.base.pool.size)
    (retained : s.plan.area ∈ q.next.reads) :
    let code := StoredNeeded.index q.next.format (r.field.bytes q.result)
    let bytes := s.plan.area.bytes q.result
    bytes.extract code (code+raw.size+1)=raw.push 0 ∧ (StringTable.mk bytes).lookup code=some (visible raw) := by
  dsimp only
  have frame := @assignPathIndices_frame _ _ _ _ (fun _ => true) _ _ _ #[]
    s.plan.area (resources q.members q.license) retained
  rw [q.encoded r hr,show s.plan.area.bytes q.result = _ from frame,s.first.wire]
  have tail := PoolAppend.countedTail s.plan.base.pool raw
  exact ⟨tail,(StringTable.lookup_of_stored_bytes _ _ _ tail).trans (congrArg some (StringTable.getD_eq_findIdx raw))⟩

def finalOwners (p : PoolSource.Plan) (result : ByteArray) := do
  need (p.owners == (← ownedSectionSymbols result)) "final allocated symbol meaning changed"
  return result

theorem Second.atCaller {actual : PathNameSource} (owners : ownedSectionSymbols (image s.plan src)=.ok s.plan.owners)
    (acquired : pathNameSource (image s.plan src)=.ok (some actual))
    (used : footprint actual = footprint q.fresh) :
    moveRawPool src s.source raw force = finalOwners s.plan q.result := by
  rw [(first_reached s.selected s.first).1]
  cases hp : s.plan with | mk base ar addr ws reads os =>
    have write := (first_reached s.selected s.first).2.1
    rw [hp] at write owners acquired
    have pre := q.preparedFor used; have found := q.headAt; have chosen := q.assigned
    rw [hp] at pre found chosen
    dsimp only [sitesOf,reset,visible] at write owners acquired pre found chosen
    dsimp only [PoolSource.finish]
    rw [write]; dsimp only [bind,Except.bind]
    rw [owners]; simp only [beq_self_eq_true,need,if_true,pure,Except.pure]
    rw [acquired]; dsimp only [bind,Except.bind]
    rw [show prepare _ _ _ _ _ _ _ _ = _ from pre]; dsimp only [bind,Except.bind]
    rw [show (_ : Array PathIndex)[0]?=_ from found]; dsimp only
    rw [chosen]; dsimp only [finalOwners,need,bind,Except.bind,pure,Except.pure]

end PoolIndex
