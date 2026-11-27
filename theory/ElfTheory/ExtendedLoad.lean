import Editor.Header

namespace ElfTheory.ExtendedLoad
open Editor.Header

private def extend (p : Entry) (size : Nat) : Entry :=
  { p with file := { p.file with len := size }, extent := size }

private def projected (pre : List Entry) (p : Entry) (post : List Entry) :=
  (pre ++ p :: post).toArray

private def legal (src : ByteArray) (ps : Array Entry) (p : Entry) (pos len : Nat) :=
  let limit := (format src).limit
  let size := pos+len-p.file.pos
  let loads := ps.toList.filter (·.kind == 1)
  p.info &&& 6 == 4 && src.size ≤ pos && len > 0 && p.file.stop ≤ src.size &&
    pos+len ≤ limit && size < limit && p.va+size ≤ limit && compatible ps 4096 &&
    (loads.zip loads.tail).all (fun (a,b) => a.va ≤ b.va) &&
    loads.all (fun r => r.file.len ≤ r.extent && r.va+r.extent ≤ limit &&
      (r.alignment ≤ 1 || (r.alignment &&& (r.alignment-1) == 0 && r.va % r.alignment == r.file.pos % r.alignment)))

private def poolReadable (ps more : Array Entry) (pos va len : Nat) :=
  pageSizes.all fun q => !compatible ps q ||
    (compatible more q && filePagesWith more q (fun flags => flags &&& 4 != 0) pos va len)

/-- Extend a fully file-backed readable LOAD. Later rows retain priority and no
    earlier LOAD ends after the original chosen row. This last condition permits
    a short source law even when the new extent spans previously unmapped pages. -/
structure Offer (src : ByteArray) (ps : Array Entry) (idx pos len : Nat) where
  pre : List Entry
  old : Entry
  post : List Entry
  split : ps = projected pre old post
  ordinal : pre.length = idx
  valid : legal src ps old pos len
  full : old.file.len = old.extent
  active : old.kind = 1 ∧ 0 < old.extent
  earlier : ∀ p ∈ pre, p.kind = 1 → p.va + p.extent ≤ old.va + old.extent
  grows : old.extent ≤ pos + len - old.file.pos
  readable : poolReadable ps (projected pre (extend old (pos+len-old.file.pos)) post)
    pos (old.va+(pos-old.file.pos)) len

namespace Offer
variable (s : Offer src ps idx pos len)
def row := extend s.old (pos+len-s.old.file.pos)
def programs := projected s.pre s.row s.post
def va := s.old.va + (pos-s.old.file.pos)
def writes : Writes :=
  let f := format src
  [f.putWord s.old.base (f.rowSize true) s.row.extent, f.putWord s.old.base f.memorySize s.row.extent]

/-- A read of an old partial file page can see new bytes at EOF even when the
    file origin is unchanged. Enroll original file spans, including origins
    projected by `fileReaders` for virtual-address subscribers. -/
def retainsEOF (_ : Offer src ps idx pos len) (files : List Area) :=
  files.all (!·.overlaps ⟨src.size,pos+len-src.size⟩)

theorem reads_pool (world : q ∈ pageSizes) (source : compatible ps q) :
    compatible s.programs q ∧ filePagesWith s.programs q (fun flags => flags &&& 4 != 0) pos s.va len := by
  simpa [poolReadable,source,programs,va,row] using List.all_eq_true.mp s.readable q world

private def selects (q lo : Nat) (p : Entry) :=
  p.kind == 1 && p.extent > 0 && p.va/q ≤ lo/q && lo/q ≤ (p.va+p.extent-1)/q

private theorem ownerAt (pre post : List Entry) (p : Entry) (q lo : Nat) :
    pageOwner (projected pre p post) q lo = (post.reverse.find? (selects q lo)).or
      (if selects q lo p then some p else pre.reverse.find? (selects q lo)) := by
  simp only [pageOwner,projected,Array.findRev?_eq_find?_reverse,List.reverse_toArray,List.find?_toArray,
    List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.find?_append,List.find?_cons]
  unfold selects
  split <;> rename_i h <;> simp [h]

/-- At any originally owned page, the projected owner has the same permissions
    and file origin for every subread, including a BSS read with no file origin.
    Originally unmapped pages are free to acquire an owner. -/
theorem retains_owner {p : Entry} (read : pageOwner ps q lo = some p) :
    ∃ r, pageOwner s.programs q lo = some r ∧ r.info = p.info ∧
      ∀ hi, fileOrigin r q lo hi = fileOrigin p q lo hi := by
  rw [s.split,ownerAt] at read
  simp only [programs,ownerAt]
  cases after : s.post.reverse.find? (selects q lo) with
  | some r =>
    simp [after] at read
    subst p
    exact ⟨r,by simp, rfl,fun _ => rfl⟩
  | none =>
    simp only [after,Option.none_or] at read
    have active := s.active
    have grown := s.grows
    have full := s.full
    by_cases was : selects q lo s.old
    · simp [was] at read
      subst p
      have last : (s.old.va+s.old.extent-1)/q ≤ (s.old.va+s.row.extent-1)/q :=
        Nat.div_le_div_right (by simp [row,extend]; omega)
      have now : selects q lo s.row := by
        simp [selects] at was
        simp [row,extend] at last
        simp [selects,row,extend,active]
        omega
      exact ⟨s.row,by simp [now],rfl,fun hi => by
        simp [fileOrigin,active,full,row,extend,show 0 < pos+len-s.old.file.pos by omega]⟩
    · simp [was] at read
      have member : p ∈ s.pre := List.mem_reverse.mp (List.mem_of_find?_eq_some read)
      have owns := List.find?_some read
      simp [selects] at owns
      have ends := s.earlier p member owns.1.1.1
      have last : (p.va+p.extent-1)/q ≤ (s.old.va+s.old.extent-1)/q :=
        Nat.div_le_div_right (by omega)
      have below : lo/q < s.old.va/q := by
        simp [selects,active] at was
        omega
      have outside : selects q lo s.row = false := by
        simp [selects,row,extend,Nat.not_le_of_gt below]
      exact ⟨p,by simp [outside,read],rfl,fun _ => rfl⟩
end Offer

/-- Pool storage begins at or after EOF. Intervening original file bytes
    acquire no writes. The caller qualifies its other metadata writes. -/
def offer? (src : ByteArray) (ps : Array Entry) (idx pos len : Nat) : Option (Offer src ps idx pos len) := do
  let pre := ps.toList.take idx
  match h : ps.toList.drop idx with
  | [] => none
  | old :: post => do
    have cut : pre ++ old :: post = ps.toList := by rw [← h]; exact List.take_append_drop ..
    have ordinal : pre.length = idx := by
      have := congrArg List.length h
      simp [pre] at *
      omega
    let size := pos+len-old.file.pos
    let before := pre.all fun p => p.kind != 1 || p.va+p.extent ≤ old.va+old.extent
    if ok : legal src ps old pos len ∧ old.file.len = old.extent ∧ (old.kind = 1 ∧ 0 < old.extent) ∧
        before ∧ old.extent ≤ size then
      let ⟨valid,full,active,earlier,grows⟩ := ok
      if read : poolReadable ps (projected pre (extend old size) post) pos (old.va+(pos-old.file.pos)) len then
        return ⟨pre,old,post,by simp [projected,cut],ordinal,valid,full,active,fun p hp kind => by
          simpa [kind] using List.all_eq_true.mp earlier p hp,grows,read⟩
    none

/-- Try aligned EOF first, so even a later mapping giving the same pool remains
    available. Otherwise place the pool in the first aligned interval beyond
    EOF disjoint from all later LOAD pages in every original world. -/
def start? (src : ByteArray) (ps : Array Entry) (idx align len : Nat) : Option Nat := do
  let old ← ps[idx]?
  guard (old.kind == 1 && old.info &&& 6 == 4 && old.extent > 0 && old.file.len == old.extent)
  let align := max align 1
  guard (old.va % align == old.file.pos % align)
  let first := firstFree [] src.size align len
  let va := old.va+(first-old.file.pos)
  -- The largest admitted page rounds each later LOAD out over all smaller worlds.
  let q ← pageSizes.reverse.find? (compatible ps)
  let areas := (ps.toList.drop (idx+1)).filterMap fun p => do
    guard (p.kind == 1 && p.extent > 0)
    let lo := p.va/q*q
    return ⟨lo,((p.va+p.extent-1)/q+1)*q-lo⟩
  let clear := firstFree (unionAreas areas) va align len
  if clear == va then return first
  let ps' := ps.setIfInBounds idx (extend old (first+len-old.file.pos))
  if poolReadable ps ps' first va len then return first
  return first+(clear-va)

end ElfTheory.ExtendedLoad
