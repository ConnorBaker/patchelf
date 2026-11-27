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

/-- Original selector and spelling equations, including the chosen reader's footprint. -/
private def fixedCapacity? (read : Replacement.Reader α) (src : ByteArray)
    (sub : ByteArray → ByteArray) (anyResident : Bool) : Option (PLift (Replacement.Source read src sub)) := do
  let ⟨l,hl⟩ ← (VersionOwners.Runtime.route src).attach
  let reader := read src.size l
  let ⟨seen,hq⟩ ← (reader.run src).toOption.attach
  let layout := {l with frame := reader.spans src ++ l.frame}
  let mut assignment : Bytes := []
  for r in l.refs do
    let i ← Word.readAt src r.word.pos r.word.len
    let x ← r.name src
    let y := VersionEdit.change sub r.role x
    let pick := (List.range r.pool.len).find? fun j => Indirect.spelling (r.pool.bytes src) j == some y &&
      (anyResident || i % 256 == j % 256)
    let index := if y == x then i else pick.getD i
    let value ← Spelling.requirements r.pool.pos r.pool.len index y
    assignment := Word.requestAt r.word.pos index r.word.len ++ value ++ assignment
  let g := l.refs.map (NeededPool.Family.options src layout l.refs (VersionEdit.demand (VersionEdit.change sub))
    ⟨0,l.pool.len⟩ (Replacement.retained src l sub))
  if yes : covers g assignment then
    return ⟨⟨l,seen,hl,ok hq,by simp [Area.stop],sufficient yes⟩⟩
  else none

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
  let ⟨capacity⟩ ← fixedCapacity? (markedReader held) mid sub anyResident
  if ready : marked src ∧ names.any (fun (r,n) => VersionEdit.change sub r n != n) ∧
      (inspect mid).toOption = some ⟨none,[]⟩ ∧ roles mid = some names ∧ subscribers mid = some aux ∧
      held.all (fun a => a.bytes mid == a.bytes src) then
    return (show CachedReplacement.Source src sub from by
      obtain ⟨m,c,a,n,k,h⟩ := ready
      exact ⟨before,m,ok hb,names,hr,c,aux,ha,ws,held,ok hw,ok a,⟨n,k⟩,
      fun r mem => beq_iff_eq.mp (List.all_eq_true.mp h r mem),
      capacity⟩)
  else none

def main : List String → IO UInt32
  | ["--unmarked",file,old,target] => do
    let src ← IO.FS.readBinFile file
    let sub := fun x => if x == old.toUTF8 then target.toUTF8 else x
    let some ⟨capacity⟩ := fixedCapacity? PoolUses.query src sub false <|> fixedCapacity? PoolUses.query src sub true | return 1
    let some v := (inspect src).toOption | return 1
    let some ⟨l,route⟩ := (VersionOwners.Runtime.route src).attach | return 1
    if stable : frozen src sub l then
      if ready : marked src = false ∧ (inspect src).toOption = some v then
        let _ := unmarked_from_source ready.1 ready.2 route stable capacity
        IO.println "unmarked original admits a compatible protected index assignment"
        return 0
    else
      IO.println "a NOTE reader can observe a writable original byte"
    return 1
  | [file,old,target] => do
    let raw ← IO.FS.readBinFile file
    let some s := check? raw old.toUTF8 target.toUTF8 false <|> check? raw old.toUTF8 target.toUTF8 true | return 1
    let _ := CachedReplacement.from_source s
    IO.println s!"original writes={s.writes.length}, held={s.held.length}, source names={s.names.length}"
    return 0
  | _ => return 2

#print axioms ElfTheory.CachedReplacement.from_source

#print axioms ElfTheory.CachedReplacement.unmarked_from_source
