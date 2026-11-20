import Patchelf.Elf.MappedPathSet
namespace Patchelf.Elf.ClassView.MappedPathSet.Before
def writeVersionMode (src : ByteArray) (s : PathNameSource) (area span : Span) (patch : ByteArray)
    (tables : List (PathNameRole × Span)) (frames : List Span) (tag : Nat) : Except String ByteArray := do
  need (tag == 15 || tag == 29) "expected search-path mode"
  let v := s.view
  let mut cells := []
  let mut reads := outsideFields area [span] ++ frames
  for (role,extent) in tables do
    let some i := role.rows.findIdx? (fun row => pathTag row.1) | throw "missing selected path tag"
    let cell := v.format.dynamic.locate .tag (extent.pos+i*v.format.dynamic.size)
    need (role.rows[i]?.map Prod.fst == some (v.format.read src cell.pos cell.len)) "path tag backing differs"
    cells := cell::cells
    reads := outsideFields extent [cell] ++ reads
  let fields := cells.eraseDups
  let support := span::fields
  reads := (← objectProtectionAt src s (.ok support)) ++ reads
  for (_,roles) in s.worlds do
    for role in roles do
      for (addr,len,sites) in ← v.observeRelocationRows src (some role.layers) role.rows
          (fun _ a t operands => (a,t.records.size,operands)) do
        if len != 0 then reads := (← v.runtimeOrigin (some role.layers) src addr len)::reads
        reads := (sites.flatten.toList.filterMap id).map (fun pos => ⟨pos,1⟩) ++ reads
  let words := (span,patch)::fields.map fun cell => (cell,StoredNeeded.encode v.format cell.len tag)
  DynamicRows.write src words (reads.filter (fun r => support.any (·.overlaps r)) |>.eraseDups)

/-- Original path support, realized bytes and observations used to authorize that write. -/
structure VersionSlot (src : ByteArray) where
  stop : Nat
  span : Span
  bytes : ByteArray
  reads : List Span
  tags : List Nat
  licensed : StoredNeeded.Licensed src [(span,bytes)] reads
  convert : Nat → Except String ByteArray

/-- The returned patch and the supports of its actual source version readings. -/
structure SlotFrom (area : Span) (index : Nat) (old text : ByteArray) (slot : VersionSlot src) : Prop where
  shape : slot.span = ⟨area.pos + index, old.size + 1⟩
  patch : slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop text
  cap : slot.stop ≤ old.size ∧ (text.size ≤ old.size → text.size ≤ slot.stop)
  enrolled : ∃ s rs, pathNameSource src = .ok (some s) ∧ versionResources src s = .ok rs ∧
    ∀ q ∈ rs, q ∈ slot.reads ∨ q.overlaps slot.span = false

/-- Authority to overwrite one original spelling in noncanonical versioned files.
    Each source role supplies its pool, references, table reads and object payloads. -/
def versionSlotFrom (src : ByteArray) (area : Span) (index : Nat) (old text : ByteArray) : Except String { slot : VersionSlot src // SlotFrom area index old text slot } := do
  let ⟨root, rooted⟩ ← StoredNeeded.marked (pathNameSource src)
  let some s := root | throw "unsupported versioned path source"
  need (supported s true && index > 0) "uninterpreted versioned path consumer"
  let roles ← pools src s
  need (!roles.isEmpty && roles.all (fun (r,p) => p == area && r.pool[index-1]? == some 0 &&
    (r.rows.filter (fun row => pathTag row.1)).map Prod.snd == #[index] &&
    (StringTable.mk r.pool).lookup index == some old)) "versioned path coordinates differ"
  let span := Span.mk (area.pos+index) (old.size+1)
  let ⟨resources, elected⟩ ← StoredNeeded.marked (versionResources src s)
  let frames := (← prepare src s 29 false).reads ++ resources
  let objects ← objectProtectionAt src s (.ok [span])
  let mut tables := s.linked.toList.map (fun r => (r,r.extent))
  for (_,rs) in s.worlds do
    for r in rs do
      tables := (r,← s.view.runtimeOrigin (some r.layers) src r.extent.pos r.extent.len)::tables
  let base := tables.map Prod.snd ++ frames ++ objects
  let add (r : Span) (xs : {xs : List Span // ∀ q ∈ resources, q ∈ xs}) :
      {xs : List Span // ∀ q ∈ resources, q ∈ xs} :=
    ⟨r :: xs.val, fun q h => List.mem_cons_of_mem _ (xs.property q h)⟩
  let mut reads : {xs : List Span // ∀ q ∈ resources, q ∈ xs} :=
    ⟨base, fun q h => by simp [base,frames,h]⟩
  for (r,_) in roles do
    for name in roleNames s r false do
      if name.size ≤ old.size && old.extract (old.size-name.size) old.size == name then
        reads := add ⟨span.pos+old.size-name.size,name.size+1⟩ reads
  need (reads.val.all (fun r => r.within src.size)) "versioned read exceeds source"
  let required := reads.val.filter (·.overlaps span)
  let before := span.bytes src
  -- Preserve the tail from the first observable byte that clearing would change.
  -- Bytes inside the requested spelling and terminator must still satisfy every read.
  let stop : {k : Nat // k ≤ old.size ∧ (text.size ≤ old.size → text.size ≤ k)} := if text.size ≤ old.size then Id.run do
    for hi : i in [text.size+1:old.size] do
      let pos := span.pos+i
      if before[i]? != some 88 && required.any (fun r => r.pos ≤ pos && pos < r.pos+r.len) then
        return ⟨i, Nat.le_of_lt hi.2.1, fun _ => Nat.le_trans (Nat.le_succ _) hi.1⟩
    return ⟨old.size, Nat.le_refl _, id⟩
    else ⟨old.size, Nat.le_refl _, id⟩
  let patch := rewritePathRange before 0 stop.val text
  let tags := roles.flatMap fun (r,_) => (r.rows.filter (fun row => pathTag row.1)).toList.map Prod.fst
  if h : StoredNeeded.Licensed src [(span,patch)] required then
    return ⟨⟨stop.val,span,patch,required,tags.eraseDups,h,
      writeVersionMode src s area span patch tables (required ++ frames)⟩,rfl,rfl,stop.property, s, resources,
      rooted, elected, by
        intro q hq
        by_cases overlap : q.overlaps span
        · left
          exact List.mem_filter.mpr ⟨reads.property q hq, overlap⟩
        · exact Or.inr (Bool.eq_false_iff.mpr overlap)⟩
  throw "versioned spelling shares changed bytes"

end Patchelf.Elf.ClassView.MappedPathSet.Before
