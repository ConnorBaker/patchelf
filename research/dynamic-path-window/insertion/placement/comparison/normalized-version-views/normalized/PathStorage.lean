import DynamicView
import SharedEdit
namespace ElfDenotation.PathStorage
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SharedFormat DirectBoundary
abbrev Use := (Nat × Nat × Nat) × Text
abbrev Range := Nat × Nat
private def field := SectionVersions.field
def contains (r : Range) (i : Nat) : Bool := r.1 ≤ i && i < r.1+r.2
def support (u : Use) : Range := (u.1.1+u.1.2.2,u.2.val.length+1)
private def entryUses (pool : SharedDynamicFormat.PoolData) (entries : List Entry) : List Use :=
  entries.filterMap fun e => if pathTag e.row.1.val then none else
    e.text.map fun text => ((pool.offset,pool.size,e.row.2.1.val),text)
private def definitionUses (pool : SharedDynamicFormat.PoolData)
    (defs : List SelectedVersionDefinitions.Definition) : List Use :=
  defs.flatMap fun d => d.auxiliaries.map fun a =>
    ((pool.offset,pool.size,a.residual.1.val),a.text)
/-- Actual decoded references, preserving every occurrence and raw index. -/
def referenceData (before : Boundary source) (view : DynamicView.Observation) : List Use :=
  let image := before.image
  let pool := image.dynamic.pool
  entryUses pool image.dynamic.entries ++ entryUses view.pool view.entries ++
    before.symbolCells.map (fun c => ((pool.offset,pool.size,c.nameIndex.toNat),c.text)) ++
    (image.needSupports.flatMap fun n =>
      ((pool.offset,pool.size,n.residual.2.2.1.val),n.filename) ::
      n.aux.map fun a => ((pool.offset,pool.size,a.residual.2.2.2.1.val),a.label)) ++
    definitionUses pool before.definitions ++ definitionUses pool before.definitionSection ++
    (image.sections.rows[image.sections.shstrIndex]?.toList.flatMap fun shstr =>
      (image.sections.rows.zip image.sections.names).map fun (r,text) =>
        ((field shstr .offset,field shstr .fileSize,field r .name),text))
private def managed (before : Boundary source) (view : DynamicView.Observation) (i : Nat) : Bool :=
  (effectiveBindings before).any (fun b => b.index == i && b.role == .pool) ||
    i == view.poolIndex || i == before.image.sections.shstrIndex
private def knownConsumer (before : Boundary source) (view : DynamicView.Observation) (i : Nat) : Bool :=
  i == before.symbols.sectionIndex || i == view.sectionIndex ||
    before.image.sections.bindings.any (fun b => b.index == i && (b.role == .dynamic || b.role == .versions)) ||
    before.definitionSelection.any (fun selected => selected.sectionIndex == i)
private def backed (row : SectionVersions.Section) : Bool :=
  field row .kind != 0 && field row .kind != 8 && 0 < field row .fileSize
private def contributors (programs : List Program) (address size : Nat) : List Range :=
  programs.filterMap fun load =>
    let lo := max address load.address.val
    let hi := min (address+size) (load.address.val+load.fileSize.val)
    if load.kind.val == 1 && lo < hi then some (load.offset.val+lo-load.address.val,hi-lo) else none
private def alternateContributors (programs : List Program) (row : SectionVersions.Section) : List Range :=
  programs.filterMap fun load =>
    let lo := max (field row .address) load.address.val
    let hi := min (field row .address+field row .fileSize) (load.address.val+load.fileSize.val)
    let offset := load.offset.val+lo-load.address.val
    if load.kind.val == 1 && lo < hi && offset != field row .offset+(lo-field row .address) then
      some (offset,hi-lo) else none
private def definitionsPins (defs : List SelectedVersionDefinitions.Definition) : List Range :=
  defs.flatMap fun d => (d.coordinate,rowSize SelectedVersionDefinitions.definitionDecl.schema) ::
    d.auxiliaries.map fun a => (a.coordinate,rowSize SelectedVersionDefinitions.auxDecl.schema)
private def hashPins (before : Boundary source) : List Range :=
  let sysv := before.hash.sysv.toList.map fun h => (4,8+4*h.buckets.size+4*h.chains.size)
  let gnu := before.hash.gnu.toList.map fun h => (0x6ffffef5,16+8*h.bloom.size+4*h.buckets.size+4*h.chains.size)
  (sysv++gnu).flatMap fun (tag,size) => before.image.dynamic.rows.flatMap fun row =>
    if row.1.val == tag then contributors before.image.programs row.2.1.val size else []
/-- Source-derived hard supports; unfamiliar linked string owners retain their whole pool. -/
def hardPins (before : Boundary source) (view : DynamicView.Observation) : List Range :=
  let image := before.image
  let pool := image.dynamic.pool
  let sections := image.sections.rows.zipIdx.flatMap fun (row,i) =>
    let own := (field row .offset,field row .fileSize)
    if managed before view i && field row .kind == 3 then
      -- An independently mapped file contributor is not operation-owned pool storage.
      (field row .offset,1) :: (if field row .flags/2%2 == 1 then
        alternateContributors image.programs row else [])
    else (if backed row then [own] else []) ++
      (if field row .flags/2%2 == 1 && field row .flags/1024%2 == 0 then
        contributors image.programs (field row .address) (field row .fileSize) else [])
  let foreign := image.sections.rows.zipIdx.flatMap fun (row,i) =>
    if knownConsumer before view i then [] else
      match image.sections.rows[field row .link]? with
      | some linked => if field linked .kind == 3 then [(field linked .offset,field linked .fileSize)] else []
      | none => [(pool.offset,pool.size)]
  let need := image.needSupports.flatMap fun n => (n.coordinate,rowSize Versions.needDecl.schema) ::
    n.aux.map fun a => (a.coordinate,rowSize Versions.auxDecl.schema)
  let payload := (TypedObservations.payloadRows image.programs).filterMap fun p =>
    if p.kind.val == 0x6474e552 then none else some (p.offset.val,p.fileSize.val)
  let tls := image.programs.flatMap fun p => if p.kind.val == 7 then
    (p.offset.val,p.fileSize.val) :: contributors image.programs p.address.val p.fileSize.val else []
  (UsefulSuccess.hashSpans source before).toOption.toList.flatten ++
  [(0,64),(image.header.phoff.val,image.programs.length*56),
    (image.header.shoff.val,image.sections.rows.length*64),(before.symbols.offset,before.symbols.count*24),
    (pool.offset,1),(view.pool.offset,1)] ++ sections ++ foreign ++ need ++
    definitionsPins before.definitions ++ definitionsPins before.definitionSection ++ hashPins before ++
    payload ++ tls ++ image.retained.map (fun r => (r.offset,r.size))
def pathSpan (before : Boundary source) : Option Range :=
  match before.image.dynamic.entries.filter (fun e => pathTag e.row.1.val) with
  | [entry] => entry.text.map fun text =>
      (before.image.dynamic.pool.offset+entry.row.2.1.val,text.val.length)
  | _ => none
/-- Only old path characters can be reclaimed; live terminators and all hard supports win. -/
def reclaim (before : Boundary source) (view : DynamicView.Observation) : Nat → Bool :=
  let path := pathSpan before
  let live := referenceData before view
  let hard := hardPins before view
  fun i => match path with
    | none => false
    | some span => if !contains span i then false else
        !live.any (fun u => contains (support u) i) && !hard.any (fun r => contains r i)
/-- Existing LiveStringPool policy byte88; source extent and every other byte are retained. -/
def byte (before : Boundary source) (view : DynamicView.Observation) : Nat → UInt8 :=
  let marked := reclaim before view
  fun i => if marked i then 88 else source.byte i
variable {source : Buffer} {before : Boundary source} {view : DynamicView.Observation}
variable {i : Nat} {span : Range} {u : Use}
theorem byte_of_not_reclaim (h : reclaim before view i = false) :
    byte before view i = source.byte i := by simp [byte,h]
theorem byte_of_outside_path (path : pathSpan before = some span) (outside : contains span i = false) :
    byte before view i = source.byte i := by simp [byte,reclaim,path,outside]
theorem byte_on_live (live : (referenceData before view).any (fun u => contains (support u) i) = true) :
    byte before view i = source.byte i := by
  cases path : pathSpan before <;> simp [byte,reclaim,path,live]
theorem byte_on_hard (hard : (hardPins before view).any (fun r => contains r i) = true) :
    byte before view i = source.byte i := by
  cases path : pathSpan before <;> simp [byte,reclaim,path,hard]
theorem byte_on_reference (member : u ∈ referenceData before view) (inside : contains (support u) i = true) :
    byte before view i = source.byte i :=
  byte_on_live (List.any_eq_true.mpr ⟨u,member,inside⟩)
end ElfDenotation.PathStorage
