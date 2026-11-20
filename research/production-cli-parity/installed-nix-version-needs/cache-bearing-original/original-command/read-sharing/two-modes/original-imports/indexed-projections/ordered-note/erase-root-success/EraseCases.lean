import EraseRoots
import PhysicalOwners
open Patchelf.Elf ClassView Reader StoredNeeded ResolutionCache ResolutionCache.Phases CacheRoles
open Patchelf.Elf ClassView StoredNeeded CacheRoles VersionSupport
open ResolutionCache ResolutionCache.Phases ResolutionCache.Projection
private def fact (P : Prop) [Decidable P] : Except String (PLift P) := requireFact P "source support declined"
private def nameSupport (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) : Except String (PLift (LiveName src ws pool i)) := do
  let ⟨n,found⟩ ← stored ((StringTable.mk (pool.bytes src)).lookup i)
  let ⟨safe⟩ ← fact (Licensed src ws [⟨pool.pos+i,n.size+1⟩])
  return ⟨n,found,safe⟩
private def wordSupport (src : ByteArray) (ws : Words) (f : Format) (area pool w : Span) : Except String (PLift (LiveWord src ws f area pool w)) := do
  let ⟨word⟩ ← fact (Licensed src ws [w])
  let ⟨provider⟩ ← nameSupport src ws pool (f.read src w.pos w.len)
  let ⟨(req,trace),walk⟩ ← marked ((requirementAt f area ⟨true,w,⟨pool.bytes src⟩,⟨pool.bytes src⟩⟩).run src)
  let ⟨safe⟩ ← fact (Licensed src ws trace)
  let ⟨aux⟩ ← allFacts (P := fun (s : Span) => LiveName src ws pool (f.read (s.bytes src) 8 4)) (fun (s : Span) => nameSupport src ws pool (f.read (s.bytes src) 8 4)) (trace.drop 2)
  return ⟨word,provider,req,trace,walk,safe,aux⟩
private def rootSupport (src : ByteArray) (ws : Words) (f : Format) (r : NeedRoot) : Except String (PLift (LiveRoot src ws f r)) := do
  let ⟨(kind,pool),linked⟩ ← stored r.linked
  let ⟨kindOK⟩ ← fact (kind = 3)
  let ⟨areaBound⟩ ← fact (r.area.within src.size = true)
  let ⟨poolBound⟩ ← fact (pool.within src.size = true)
  let ⟨(words,trace),walk⟩ ← marked ((versions f r.area r.area.pos r.count).run src)
  let ⟨safe⟩ ← fact (Licensed src ws trace)
  let ⟨each⟩ ← allFacts (P := LiveWord src ws f r.area pool) (wordSupport src ws f r.area pool) words
  return ⟨pool,words,trace,kindOK ▸ linked,areaBound,poolBound,walk,safe,each⟩
private def support (src : ByteArray) (e : ElfFile) (sh n : Nat) : Option (PLift (NeedSource e src sh n)) := do
  let P (i : Fin e.sections.size) := i.val ≠ n →
    let row := originalRow src sh i.val
    readU32 row 4 = 0x6ffffffe → (readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < n) ∧ (readU32 row 40).toNat ≠ n
  letI (i : Fin e.sections.size) : Decidable (P i) := by unfold P; dsimp only; infer_instance
  if hit : ∀ i, P i then return ⟨⟨fun i hi k => hit ⟨i,hi⟩ k⟩⟩ else none

private def certify (src : ByteArray) (pe : ParsedElf) (pt : parse src = .ok pe) (a : Ready src pe.elf) :
    Option (PLift (roots a.v (fun j => Projection.field src a.x.val a.v.format a.v.format.sectionTable (a.v.shBase j) .info) =
      roots a.old (countAt a.old src))) := do
  let ⟨req⟩ ← support src pe.elf a.g.sh a.n
  if held : Licensed src a.x.val [⟨40,8⟩] then
    if f : a.old.format = le64 then
      if t : a.v.format = le64 then
        let g := a.sectionOrigins pe pt held f t
        if quiet : (a.old.sections[a.n]'(g.oldCount ▸ g.removed)).kind ≠ 0x6ffffffe then
          return ⟨a.orderedRoots g req quiet⟩
        else none
      else none
    else none
  else none

private def linked (src : ByteArray) (a : Ready src e)
    (order : roots a.v (fun j => Projection.field src a.x.val a.v.format a.v.format.sectionTable (a.v.shBase j) .info) =
      roots a.old (countAt a.old src)) : Except String (PLift (∃ q ds,
      sectionResult src a.x.val a.old a.v a.valid = .ok q ∧ q.val = .ok ds ∧
      PathVersionNeeds.sections src a.old = .ok ds ∧ PathVersionNeeds.sections (emit src a.x.val) a.v = .ok ds)) := do
  let ⟨fmt⟩ ← fact (a.v.format.wide = a.old.format.wide ∧ a.v.format.msb = a.old.format.msb)
  let ⟨live⟩ ← allFacts (P := LiveRoot src a.x.val a.old.format)
    (rootSupport src a.x.val a.old.format) (roots a.old (countAt a.old src))
  return ⟨sectionResult_source_total src a.x.val a.old a.v a.valid fmt order live⟩

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    match pt : parse src with
    | .error why => IO.println s!"{file}: parse error {repr why}"
    | .ok pe =>
      let some (n,rt) ← IO.ofExcept (cacheOwner src pe.elf) | throw (IO.userError "no cache")
      let g ← IO.ofExcept (geometry src pe.elf n rt)
      let old ← IO.ofExcept (view src)
      let roots := roots old (countAt old src)
      let names := (PathVersionNeeds.sections src old).isOk
      let raw := (support src pe.elf g.sh n).isSome
      let a := sourceReady src pe.elf
      let (admitted,complete) := match a with
        | none => (false,false)
        | some ready => match certify src pe pt ready with
          | none => (false,false)
          | some ⟨ord⟩ => (true,(linked src ready ord).isOk)
      IO.println s!"{file}: roots={roots.length} count/link={raw} ready={a.isSome} ordered={admitted} original reader={names} certified sections={complete}"
