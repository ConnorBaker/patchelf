import ElfTheory.FirstPath

namespace PoolAssignmentSource
open Editor Header ElfTheory NeededRead VersionOwners

private def verified (P : Prop) [Decidable P] : Option (PLift P) := if h : P then some ⟨h⟩ else none
abbrev sub (fromName toName : ByteArray) (r : Role) (s : ByteArray) :=
  VersionEdit.change (fun x => if x == fromName then toName else x) r s
abbrev move (target : Area) (r : Ref) : Ref := {r with pool := target}
abbrev update (before renamed : ByteArray) (row : Observation) : Observation :=
  (row.1,sub before renamed row.1 row.2)

/-- Proposed scalar bytes at their file coordinates must agree with the complete schedule. -/
def scalar (v : View) (a : Area) (i : Nat) : Option (PLift (viewWord v a.pos a.len = some i)) := do
  let ⟨room,fit,granted⟩ ← verified (a.stop ≤ v.size ∧ i < 256^a.len ∧
    (∀ d ∈ Word.requestAt a.pos i a.len, Probe.read d.1 (viewByte v) = d.2))
  return ⟨by simp [viewWord,show a.pos+a.len ≤ v.size from room,(Word.requestAt_iff _ _ _ _ fit).mp granted]⟩

structure Names where
  path : ByteArray
  before : ByteArray
  renamed : ByteArray

abbrev withPath (pool : ByteArray) (n : Names) := pool ++ n.path.push 0
abbrev blob (pool : ByteArray) (n : Names) := withPath pool n ++ n.renamed.push 0

private def nameAt (src : ByteArray) (original target : Area) (v : View) (n : Names)
    (installed : v.area target = blob (original.bytes src) n) (clean : 0 ∉ n.renamed.data) (r : Ref) :
    Option (PLift (∃ x, observeRef src r = some x ∧ observeRefView v (move target r) = some (update n.before n.renamed x))) := do
  let ⟨i,wi⟩ ← (Word.readAt src r.word.pos r.word.len).attach
  let pool := original.bytes src
  let localPool := r.pool.bytes src
  let ⟨origin,bound⟩ ← verified (r.pool.pos = original.pos ∧ r.pool.stop ≤ original.stop)
  let suffix := src.extract r.pool.stop original.stop
  let ⟨old,ok⟩ ← (StringPool.lookup localPool i).toOption.attach
  have sourceName : StringPool.lookup localPool i = .ok old := by
    cases h : StringPool.lookup localPool i <;> simp_all [Except.toOption]
  have joined : pool = localPool ++ suffix := by
    simpa only [pool,localPool,suffix,Area.bytes,origin] using
      ByteArray.extract_eq_extract_append_extract (a:=src) r.pool.stop (by simp [Area.stop,origin]) bound
  have opened := joined ▸ StringPool.retained _ suffix sourceName
  let value := sub n.before n.renamed r.role old
  let j := if value = old then i else (withPath pool n).size
  let ⟨word⟩ ← scalar v r.word j
  have choice : value = old ∨ value = n.renamed := by
    by_cases e : old = n.before <;> cases h : r.role <;> simp [value,sub,h,VersionEdit.change,e]
  have lookup : StringPool.lookup (blob pool n) j = .ok value := by
    by_cases same : value = old
    · simpa [j,same,blob,withPath] using StringPool.retained _ (n.renamed.push 0) (StringPool.retained _ (n.path.push 0) opened)
    · rw [show j = (withPath pool n).size from ite_eq_right same,choice.resolve_left same]
      exact StringPool.allocated (withPath pool n) n.renamed clean
  have storedLookup : StringPool.lookup (blob (original.bytes src) n) j = .ok value := lookup
  return ⟨(r.role,old),by
    simp only [observeRef,observeRefWith,Ref.name,indexedName,wi,Option.bind_some,Indirect.spelling]
    exact congrArg (Option.map (r.role, ·)) (congrArg Except.toOption sourceName),
    by simp only [observeRefView,observeRefWith,Ref.nameView,indexedName,word,Option.bind_some,installed,
          Indirect.spelling,storedLookup]; rfl⟩

/-- Full role sequence from source operand coordinates, one newly active RUNPATH slot and a
    single final routing result. Existing decoded names need not survive at an intermediate stage. -/
def assigned (src : ByteArray) (ws : Writes) (l : NeededRead.Layout) (original target slot : Area) (n : Names) :
    Option (PLift (∀ m : NeededRead.Layout, m.refs = ⟨.runpath,target,slot⟩ :: l.refs.map (move target) →
      ∃ xs, observeWith (some l) (·.name src) = some xs ∧
        observeWith (some m) (·.name (emit src ws)) =
          some ((.runpath,n.path)::xs.map (update n.before n.renamed)))) := do
  let v := View.schedule src ws
  let pool := original.bytes src
  let ⟨installed,cleanPath,cleanNext⟩ ← verified (v.area target = blob pool n ∧ 0 ∉ n.path.data ∧ 0 ∉ n.renamed.data)
  let ⟨newWord⟩ ← scalar v slot pool.size
  let check := nameAt src original target v n installed cleanNext
  let ⟨each⟩ ← verified (∀ r ∈ l.refs, (check r).isSome = true)
  return ⟨by
    obtain ⟨xs,before,names⟩ := NeededPool.mappedNames (ps:=l.refs)
      (old:=observeRef src) (new:=fun r => observeRefView v (move target r)) (sub:=update n.before n.renamed)
      (fun r mem => ((check r).get (each r mem)).down)
    have pathLookup := StringPool.retained _ (n.renamed.push 0) (StringPool.allocated pool n.path cleanPath)
    have pathName : observeRefView v ⟨.runpath,target,slot⟩ = some (.runpath,n.path) := by
      simp [observeRefView,observeRefWith,Ref.nameView,indexedName,newWord,installed,Indirect.spelling,blob,withPath,pathLookup,pool,Except.toOption] at *
    intro m shape
    refine ⟨xs,before,?_⟩
    change m.refs.mapM (observeRef (emit src ws)) = _
    rw [shape]
    have agree (r : Ref) : observeRef (emit src ws) r = observeRefView v r := by
      simp [v,View.schedule_eq,observeRef,observeRefView]
    simp only [List.mapM_cons,funext agree,pathName,List.mapM_map,Function.comp_def,names]
    rfl⟩

deriving instance DecidableEq for Ref

/-- An endpoint routing pass is already needed for the auxiliary observation.
    Compare its ordered coordinates to the source-derived roster and return the
    actual layout with a proof of the names. No role spelling is read on the endpoint. -/
def publication (src : ByteArray) (ws : Writes) (l : NeededRead.Layout)
    (oldPool target slot : Area) (n : Names) :
    Option {m : NeededRead.Layout // Runtime.route (emit src ws) = some m ∧
      (Runtime.route src = some l → ∃ xs, Runtime.observe src = some xs ∧
        Runtime.observe (emit src ws) = some (((.runpath,n.path)::xs).map (update n.before n.renamed)))} := do
  let ⟨m,elected⟩ ← (Runtime.routeView (View.schedule src ws)).attach
  let ⟨shape⟩ ← verified (m.refs = ⟨.runpath,target,slot⟩ :: l.refs.map (move target))
  let ⟨supply⟩ ← assigned src ws l oldPool target slot n
  let final : Runtime.route (emit src ws) = some m := by simpa only [View.schedule_eq] using elected
  return ⟨m,final,by
    intro source
    obtain ⟨xs,was,now⟩ := supply m shape
    change observeWith (some m) _ = some (((.runpath,n.path)::xs).map (update n.before n.renamed)) at now
    exact ⟨xs,by simpa only [Runtime.observe,observeAt,Runtime.route,source] using was,
      by simpa only [Runtime.observe,observeAt,Runtime.route,final] using now⟩⟩
end PoolAssignmentSource
