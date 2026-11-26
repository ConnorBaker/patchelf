import ElfTheory.CachedReplacement
open Editor Editor.Header Editor.ResolutionNote ElfTheory ElfTheory.CachedReplacement NeededPool Coordinates

private def covers (groups : List Choices) (q : Bytes) :=
  decide (Consistent q) && groups.all fun g => g.any fun a => a.all fun v => q.contains v

private theorem sufficient (h : covers gs q) : Compatible gs := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨consistent,all⟩ := h
  refine ⟨q,consistent,by simp,?_⟩
  intro g m
  obtain ⟨a,belongs,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp all g m)
  exact ⟨a,belongs,fun i m => by simpa using List.all_eq_true.mp ok i m⟩

private theorem ok {x : Except String α} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

/-- Supply a concrete consistent assignment for the cached inputs of needed_cache.py.
    Candidate indices come from original string lookups before either edit runs. -/
def check? (src old newName : ByteArray) (anyResident : Bool) :
    Option (CachedReplacement.Source src (fun n => if n == old then newName else n)) := do
  let sub := fun n => if n == old then newName else n
  let ⟨before,hb⟩ ← (inspect src).toOption.attach
  let ⟨names,hr⟩ ← (roles src).attach
  let ⟨aux,ha⟩ ← (subscribers src).attach
  let ⟨(ws,held),hw⟩ ← (erasure (storage src) src).toOption.attach
  let mid := emit src ws
  let ⟨l,hl⟩ ← (VersionOwners.route mid).attach
  let reader := markedReader held mid.size l
  let ⟨seen,hq⟩ ← (reader.run mid).toOption.attach
  let layout := {l with frame := reader.spans mid ++ l.frame}
  let mut assignment : Bytes := []
  for r in l.refs do
    let i ← Word.readAt mid r.word.pos r.word.len
    let x ← r.name mid
    let y := VersionEdit.change sub r.role x
    let pick := (List.range r.pool.len).find? fun j => Indirect.spelling (r.pool.bytes mid) j == some y &&
      (anyResident || i % 256 == j % 256)
    let index := if y == x then i else pick.getD i
    let value ← Spelling.requirements r.pool.pos r.pool.len index y
    assignment := Word.requestAt r.word.pos index r.word.len ++ value ++ assignment
  let g := l.refs.map (NeededPool.Family.options mid layout l.refs (VersionEdit.demand (VersionEdit.change sub))
    ⟨0,l.pool.len⟩ (Replacement.retained mid l sub))
  if ready : marked src ∧ names.any (fun (r,n) => VersionEdit.change sub r n != n) ∧
      (inspect mid).toOption = some ⟨none,[]⟩ ∧ roles mid = some names ∧ subscribers mid = some aux ∧
      held.all (fun a => a.bytes mid == a.bytes src) ∧ covers g assignment then
    return (show CachedReplacement.Source src sub from by
      obtain ⟨m,c,a,n,k,h,y⟩ := ready
      exact ⟨before,m,ok hb,names,hr,c,aux,ha,ws,held,ok hw,ok a,⟨n,k⟩,
      fun r mem => beq_iff_eq.mp (List.all_eq_true.mp h r mem),
      l,seen,hl,ok hq,by simp [Area.stop],sufficient y⟩)
  else none

def main : List String → IO UInt32
  | [file,old,target] => do
    let raw ← IO.FS.readBinFile file
    let some s := check? raw old.toUTF8 target.toUTF8 false <|> check? raw old.toUTF8 target.toUTF8 true | return 1
    let _ := CachedReplacement.from_source s
    IO.println s!"original writes={s.writes.length}, held={s.held.length}, source names={s.names.length}"
    return 0
  | _ => return 2

#print axioms ElfTheory.CachedReplacement.from_source
