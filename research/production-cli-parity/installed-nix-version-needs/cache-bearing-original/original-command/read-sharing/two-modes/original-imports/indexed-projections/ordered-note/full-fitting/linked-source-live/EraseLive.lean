import WalkNames
import LinkedVersionSpans
open Patchelf.Elf ClassView StoredNeeded VersionSupport
namespace CacheRoles
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem mapM_ok_each {f : α → Except String β} {xs : List α}
    (h : xs.mapM f = .ok ys) : ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x with
    | error e => simp [List.mapM_cons,hx,bind,Except.bind] at h
    | ok y =>
      cases ht : xs.mapM f with
      | error e => simp [List.mapM_cons,hx,ht,bind,Except.bind,Functor.map,Except.map] at h
      | ok rest =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨y,hx⟩
        · exact ih ht z hz

theorem collectCommon_ok_each
    {f g : α → Except String β} {one : ∀ x, Except String (Common (f x) (g x))}
    {q : Common (xs.mapM f) (xs.mapM g)}
    (h : collectCommon one xs = .ok q) : ∀ x ∈ xs, ∃ c, one x = .ok c := by
  unfold collectCommon at h
  generalize hs : marked (xs.mapM (fun x => (one x).map Subtype.val)) = check at h
  cases check with
  | error e => simp [Functor.map,Except.map,bind,Except.bind] at h
  | ok record =>
    obtain ⟨rs,read⟩ := record
    intro x hx
    obtain ⟨y,hy⟩ := mapM_ok_each read x hx
    cases hc : one x with
    | error e => simp [hc,Except.map] at hy
    | ok c => exact ⟨c,rfl⟩

theorem poolPlan_word_live {project : Project α}
    {one : WordPlan project src ws f area pool}
    {result : Common (projectWord project f src area pool w) (projectWord project f (emit src ws) area pool w)}
    (plan : poolPlan project src ws f area pool = .ok one)
    (done : one w = .ok result)
    (source : projectWord project f src area pool w = .ok value) :
    LiveWord src ws f area pool w := by
  unfold poolPlan at plan
  cases hp : requireFact (Licensed src ws [pool]) "cache compaction changes the linked version string pool" with
  | error e => simp [hp,Functor.map,Except.map,bind,Except.bind] at plan
  | ok p =>
    simp only [hp,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at plan
    subst one
    cases hw : requireFact (Licensed src ws [w]) "unlicensed original version read" with
    | error e => simp [hw] at done
    | ok word =>
      cases markedRead : marked ((requirementAt f area ⟨true,w,⟨pool.bytes src⟩,⟨pool.bytes src⟩⟩).run src) with
      | error e => simp [hw,markedRead,bind,Except.bind] at done
      | ok record =>
        obtain ⟨⟨req,trace⟩,hr⟩ := record
        cases ht : requireFact (Licensed src ws trace) "unlicensed original version read" with
        | error e => simp [hw,markedRead,ht,bind,Except.bind,Functor.map,Except.map] at done
        | ok traceSafe =>
          cases found : (StringTable.mk (pool.bytes src)).lookup (f.read src w.pos w.len) with
          | none => simp [projectWord,found] at source
          | some name =>
            exact ⟨word.down,liveName_of_pool p.down found,req,trace,hr,traceSafe.down,
              fun s hs => by
                obtain ⟨name,_,hn⟩ := (requirement_support hr s hs).2.2
                exact liveName_of_pool p.down hn⟩
theorem poolRoot_live {project : Project α}
    {q : Common (decodeWith project f src r) (decodeWith project f (emit src ws) r)}
    (seen : rootResult project src ws f (poolPlan project src ws f) why r = .ok q)
    (good : q.val = .ok values) :
    ∃ pool, r.linked = some (3,pool) ∧ Licensed src ws [pool] ∧ LiveRoot src ws f r := by
  have source := q.property.1.trans good
  unfold rootResult at seen
  split at seen
  next linked => simp [decodeWith,linked,bind,Except.bind] at source
  next kind pool linked =>
    have bounds : r.area.within src.size = true ∧ kind=3 ∧ pool.within src.size=true := by
      by_cases h : (r.area.within src.size && kind == 3 && pool.within src.size) = true
      · simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using h
      · simp [decodeWith,linked,need,h,bind,Except.bind] at source
    obtain ⟨room,rfl,poolRoom⟩ := bounds
    cases plan : poolPlan project src ws f r.area pool with
    | error e => simp [plan,bind,Except.bind] at seen
    | ok one =>
      have poolSafe : Licensed src ws [pool] := by
        unfold poolPlan at plan
        cases hp : requireFact (Licensed src ws [pool]) "cache compaction changes the linked version string pool" with
        | error e => simp [hp,bind,Except.bind,Functor.map,Except.map] at plan
        | ok p => exact p.down
      cases record : marked ((versions f r.area r.area.pos r.count).run src) with
      | error e => simp [plan,record,bind,Except.bind] at seen
      | ok stored =>
        obtain ⟨⟨words,trace⟩,walk⟩ := stored
        cases safe : requireFact (Licensed src ws trace) why with
        | error e => simp [plan,record,safe,bind,Except.bind] at seen
        | ok licensed =>
          cases collected : collectCommon one words with
          | error e => simp [plan,record,safe,collected,bind,Except.bind,Functor.map,Except.map] at seen
          | ok data =>
            have countRoom := versions_count walk
            have wordReads : words.mapM (projectWord project f src r.area pool) = .ok values := by
              simpa only [decodeWith,linked,room,poolRoom,beq_self_eq_true,Bool.true_and,need,
                countRoom,decide_true,walk,bind,Except.bind,pure,Except.pure,ite_true] using source
            refine ⟨pool,linked,poolSafe,pool,words,trace,linked,room,poolRoom,walk,licensed.down,?_⟩
            intro w hw
            obtain ⟨cell,called⟩ := collectCommon_ok_each collected w hw
            obtain ⟨value,read⟩ := mapM_ok_each wordReads w hw
            exact poolPlan_word_live plan called read
end CacheRoles
#print axioms CacheRoles.poolPlan_word_live
