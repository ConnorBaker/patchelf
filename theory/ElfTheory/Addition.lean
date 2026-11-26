import ElfTheory.Removal
import ElfTheory.LoadMapping
import ElfTheory.TableReplacement
import Std.Data.TreeSet.Basic

namespace ElfTheory.Addition
open Editor Editor.Header Editor.Dynamic

/-- Upstream inserts each requested name once in unsigned-byte lexical order. -/
def ordered (requests : List ByteArray) : List ByteArray :=
  (Std.TreeSet.ofList requests (fun a b => compare a.data b.data)).toList

private def intern (name : ByteArray) : StateT ByteArray Option Nat := fun pool =>
  if clean : 0 ∉ name.data then
    let choice := StringPool.internAt pool 0 name clean
    some (choice.index,choice.bytes)
  else none

/-- Project the requested spellings onto the existing table binding. The new tail
    may be written only where all originally enlisted object and name reads agree. -/
private def stage? (src : ByteArray) (names : List ByteArray) (moved : Bool) : Option (Writes × List Nat) := do
  let ⟨l,el⟩ ← (VersionOwners.route src).attach
  let ⟨roles,er⟩ ← (VersionOwners.observe src).attach
  let base := TableExtent.original l
  let (indices,packed) ← (names.mapM intern).run (base.bytes src)
  if packed.size == base.len then return ([],indices)
  let i : TableReplacement.Input src := ⟨l,el,roles,er,packed.size⟩
  let p ← i.prepare? moved
  let file := p.fields.materialize src i.length
  let ws := [(p.fields.target.pos+base.len,packed.extract base.len packed.size)]
  let keep := p.layout.frame ++ ((PoolUses.queryWith p.sites file.size p.layout).spans file) ++
    ((PoolUses.query file.size p.layout).spans file) ++ [base,⟨p.fields.target.pos,base.len⟩]
  guard (p.fields.target.stop ≤ file.size && preserves file keep ws)
  return (p.fields.schedule src ++ ws,indices)

private def occupants : List Removal.Row → List Nat → List Removal.Row
  | [], is => is.map (1,·)
  | r :: rs, is =>
    if r.1 == 1 then match is with
      | [] => occupants rs []
      | i::js => (1,i) :: occupants rs js
    else r :: occupants rs is

private theorem projections (rs : List Removal.Row) (indices : List Nat) (p : Removal.Row → Bool)
    (other : ∀ i, p (1,i) = false) :
    NeededRead.values (occupants rs indices) 1 = indices ∧
    (occupants rs indices).filter p = rs.filter p := by
  have cons (r : Removal.Row) (rest : List Removal.Row) : NeededRead.values (r::rest) 1 =
      if r.1 = 1 then r.2 :: NeededRead.values rest 1 else NeededRead.values rest 1 := by
    rcases r with ⟨tag,v⟩; by_cases h : tag = 1 <;> simp [NeededRead.values,h]
  induction rs generalizing indices with
  | nil => simp [occupants,NeededRead.values,List.filterMap_map,Function.comp_def,other]
  | cons r rs ih =>
    rcases r with ⟨tag,v⟩
    by_cases dep : tag = 1
    · subst tag
      cases indices with
      | nil => simpa [occupants,List.filter_cons,other] using ih []
      | cons j js =>
        obtain ⟨n,f⟩ := ih js
        simp [occupants,cons,n,other,f]
    · obtain ⟨n,f⟩ := ih indices
      simp [occupants,dep,cons,n,List.filter_cons,f]

/-- Source reads, new spellings and the stopped row encoding, before publication. -/
structure Input (src : ByteArray) (requests : List ByteArray) where
  original : Removal.Original src
  stage : Writes
  bound : Removal.Original (emit src stage)
  sized : (emit src stage).size = src.size
  sameRoot : bound.root.named.file = original.root.named.file ∧ bound.root.runtime.va = original.root.runtime.va
  mapping : LoadMapping.agrees original.root.programs bound.root.programs
  raw : ByteArray
  after : List Removal.Row
  encoded : DynamicRows.scan bound.root.f raw = .ok after
  samePools : Removal.key after = Removal.key bound.rows
  named : Removal.names bound.tables after = some (original.lines.map (ordered requests ++ ·))

def input? (src : ByteArray) (requests : List ByteArray) (moved : Bool) : Option (Input src requests) := do
  let orig ← Removal.original? src
  let (stage,indices) ← stage? src (ordered requests) moved
  let file := emit src stage
  let o ← Removal.original? file
  if source : file.size = src.size ∧ o.root.named.file = orig.root.named.file ∧
      o.root.runtime.va = orig.root.runtime.va ∧ o.lines = orig.lines ∧
      (∀ t ∈ o.tables, indices.mapM (Indirect.spelling t) = some (ordered requests)) ∧
      LoadMapping.agrees orig.root.programs o.root.programs then
    let old := o.rows.dropLast
    let added := indices ++ NeededRead.values o.rows 1
    let live := occupants old added
    let f := o.root.f
    let table := o.root.named.file.bytes file
    let (_,term) ← (Named.cellAt f table live.length).toOption
    let after := live ++ [(0,term)]
    if room : (∀ r ∈ live, r.1 ≠ 0) ∧ live.length < table.size / (2*f.width) ∧
        ∀ r ∈ after, r.1 < 256^f.width ∧ r.2 < 256^f.width then
      have encoded := (DynamicRows.write_reads f table live term room.1 room.2.1 room.2.2).2
      have proj := projections old added (fun r => r.1 == 5 || r.1 == 10) (by simp)
      have keys : Removal.key after = Removal.key o.rows := by
        obtain ⟨all,stop,shape,_,_,_⟩ := scanned o.scan
        calc Removal.key after = Removal.key old := by simpa [Removal.key,after,live] using proj.2
             _ = Removal.key o.rows := by simp [Removal.key,old,shape]
      have ix : NeededRead.values after 1 = added := by
        simpa [after,NeededRead.values,List.filterMap_append,live] using proj.1
      have effect : Removal.names o.tables after = some (orig.lines.map (ordered requests ++ ·)) := by
        unfold Removal.names; rw [ix,← source.2.2.2.1]
        exact Removal.mapM_image o.nameRead fun t member ns before => by
          change (indices ++ NeededRead.values o.rows 1).mapM (Indirect.spelling t) = some (ordered requests ++ ns)
          rw [List.mapM_append,source.2.2.2.2.1 t member,before]; rfl
      return ⟨orig,stage,o,source.1,⟨source.2.1,source.2.2.1⟩,source.2.2.2.2.2,_,after,encoded,keys,effect⟩
    else none
  else none

private def Input.writes (i : Input src ns) := i.stage ++ [(i.bound.root.named.file.pos,i.raw)]

/-- Enroll original subscribers and original startup slots through both stages. -/
def Input.protection? (i : Input src ns) : Option (List Area) := do
  let g := i.original.root
  let seen ← Removal.subscribers? src g i.original.rows (i.writes.map fun (p,b) => ⟨p,b.size⟩)
  let _ ← Removal.licensesStartup? src g i.original.rows i.after seen
  return seen

structure Plan (src : ByteArray) (requests : List ByteArray) where
  input : Input src requests
  rows : Removal.FilePlan (emit src input.stage)
  located : rows.input = input.bound
  encoded : rows.raw = input.raw
  lines : rows.lines = input.original.lines.map (ordered requests ++ ·)
  spans : List Area
  originalSpans : input.protection? = some spans
  frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans input.writes

private theorem place_raw {o : Removal.Original src}
    {after raw encoded desired keys reads p} (placed : o.place? after raw encoded desired keys reads = some p) :
    p.val.raw = raw := by
  cases h : o.support? after raw with
  | none => simp [Removal.Original.place?,h,Option.attach] at placed
  | some xs =>
    by_cases room : Removal.licensed o raw xs
    · simp [Removal.Original.place?,h,Option.attach,room] at placed
      rw [←placed]
    · simp [Removal.Original.place?,h,Option.attach,room] at placed

private def qualify? (i : Input src ns) : Option (Plan src ns) := do
  let ⟨spans,found⟩ ← i.protection?.attach
  if frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes then
    let ⟨⟨p,ok⟩,built⟩ ← (i.bound.place? i.after i.raw i.encoded _ i.samePools i.named).attach
    return ⟨i,p,ok.1,place_raw built,ok.2.2,spans,found,frame⟩
  else none

def prepare? (src : ByteArray) (requests : List ByteArray) :=
  [false,true].findSome? fun moved => (input? src requests moved).bind qualify?

def add? (src : ByteArray) (requests : List ByteArray) :=
  (prepare? src requests).map (fun p => p.rows.output)

/-- Original qualifying resources: one table binding and encoded row sequence, old
    subscribers through the complete writes, and a licensed fixed-size row publication. -/
def Source (src : ByteArray) (requests : List ByteArray) : Prop :=
  ∃ (moved : Bool) (i : Input src requests) (spans extra : List Area), input? src requests moved = some i ∧
    i.protection? = some spans ∧ ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes) ∧
    i.bound.support? i.after i.raw = some extra ∧ Removal.licensed i.bound i.raw extra

theorem from_source (h : Source src requests) : ∃ (p : Plan src requests) (out : ByteArray),
    prepare? src requests = some p ∧ add? src requests = some out ∧ out.size = src.size ∧
    Removal.observe src = some (p.input.original.rows,p.input.original.lines) ∧
    Removal.observe out = some (p.rows.after,p.input.original.lines.map (ordered requests ++ ·)) ∧
    (Removal.roots out.size).run.run out = .ok p.input.bound.root ∧
    ∀ a ∈ p.spans, a.bytes out = a.bytes src := by
  obtain ⟨m,i,spans,extra,bound,found,framed,support,room⟩ := h
  have existsPlan : (prepare? src requests).isSome := by
    apply List.findSome?_isSome_iff.mpr
    exact ⟨m,by cases m <;> simp,by
      simp [bound,qualify?,found,framed.2,Removal.Original.place?,support,room,Option.attach]
      exact framed.1⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp existsPlan
  refine ⟨p,?_⟩
  have effect := p.rows.realizes
  refine ⟨_,hp,by simp [add?,hp],effect.1.trans p.input.sized,p.input.original.observed,?_,?_,?_⟩
  · rw [←p.lines]; exact effect.2.2.1
  · rw [effect.1]
    have same := (Removal.roots (emit src p.input.stage).size).run.locality _ p.rows.output fun a m =>
      effect.2.2.2 a (List.mem_append_left _ (List.mem_append_left _ m))
    rw [same,p.rows.input.directory,p.located]
  · intro a ha
    have equal := OldStorage.emit_keeps src p.input.writes p.spans a p.frame.2 ha (p.frame.1 a ha)
    simpa only [Input.writes,emit,List.foldl_append,Removal.FilePlan.output,p.located,p.encoded] using equal

end ElfTheory.Addition
