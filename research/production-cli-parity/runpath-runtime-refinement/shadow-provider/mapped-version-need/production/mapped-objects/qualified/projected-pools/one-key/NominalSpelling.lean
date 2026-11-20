import SourceSpellingRole
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView
namespace VersionWord.Joint

/-- Forget the read trace only after deriving the concrete value from the same query. -/
abbrev contents (q : Q α) (bs : ByteArray) : Except String α := Prod.fst <$> q.run bs

theorem contents_bind (q : Q α) (k : α → Q β) (bs : ByteArray) :
    contents (q >>= k) bs = contents q bs >>= (fun x => contents (k x) bs) := by
  change Prod.fst <$> ((thenQ q k).run bs) = _
  simp only [thenQ]
  cases x : q.run bs with
  | error => simp [contents,x,Functor.map,Except.map,Bind.bind,Except.bind]
  | ok val =>
    obtain ⟨a,tr⟩ := val
    change (Prod.fst <$> (do let (b,s) ← (k a).run bs; pure (b,tr++s))) = _
    cases y : (k a).run bs <;> simp [contents,x,y,Functor.map,Except.map,Bind.bind,Except.bind,pure,Except.pure]

theorem contents_pure (a : α) (bs : ByteArray) : contents (pure a) bs = .ok a := rfl
theorem contents_fetch (s : Span) (bs : ByteArray) : contents (fetch s) bs = .ok (s.bytes bs) := rfl
theorem contents_lift (v : Except String α) (bs : ByteArray) : contents (liftE v) bs = v := by cases v <;> rfl
theorem contents_guard (ok : Bool) (msg : String) (bs : ByteArray) :
    contents (guardQ ok msg) bs = need ok msg := contents_lift _ _
theorem contents_fail (msg : String) (bs : ByteArray) : contents (fail msg : Q α) bs = .error msg := rfl
def contents_replay (q : Q α) (src : ByteArray) (ws : Words) :
    Except String { a // contents q (emit src ws) = .ok a } := by
  exact do
    let ⟨(a,tr),read⟩ ← NeededRoleRows.record (q.run src)
    let ⟨lic⟩ ← NeededRoleRows.needProof (Licensed src ws tr) "changed structural dependency data"
    return ⟨a,by rw [contents,q.replay read (fun s m => emit_read lic m)]; rfl⟩
def dynamicShape (v : View) (dynAddress : Nat) (file : Span) (rows : List (Nat × Span))
    (s : ClassView.Section) : Bool :=
  let owns := fun (s : ClassView.Section) => s.kind == 6 && s.addr == dynAddress && s.file.pos == file.pos
  let exact := fun (s : ClassView.Section) => owns s && s.file.len == file.len
  if v.sections.any exact then exact s else owns s && (rows.length+1)*v.format.dynamic.size ≤ s.file.len

-- This source profile covers the nominal, unversioned DYNAMIC selector.
-- Independently mapped GNU requirements remain in the companion role proof.
private theorem singleton_value {tag : Nat} {rows : List (Nat × Span)} {s : Span}
    (x : rows.filter (fun r => r.1 == tag) = [(tag,s)]) (v : View) (b : ByteArray) :
    contents (do let [(_,s)] := rows.filter (fun r => r.1 == tag) | fail "missing or duplicate DYNAMIC coordinate"
                 scalar v.format s) b = .ok (v.format.read (s.bytes b) 0 s.len) := by
  rw [x]; rfl
private theorem ok_bind_value (a : α) (k : α → Except String β) : (Except.ok a >>= k) = k a := rfl

theorem nominal_select {bs : ByteArray} {v : View} {pg sec : Nat → Slot → Nat}
    {di si : Nat} {dyn rt : Span} {rows : List (Nat × Span)} {sh pool : ClassView.Section}
    {s5 s10 : Span}
    (headerRead : contents (tables bs.size) bs = .ok (v,pg,sec))
    (first : uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC" = .ok di)
    (backing : v.backingWith bs.size pg (pg di .address) (pg di .fileSize) = .ok dyn)
    (geometry : (dyn.pos == pg di .offset && dyn.len%v.format.dynamic.size == 0) = true)
    (r : contents (dynamicRows v.format dyn.pos (dyn.len/v.format.dynamic.size)) bs = .ok rows)
    (idx : uniqueIndex v.sections (dynamicShape v (pg di .address) dyn rows) "SHT_DYNAMIC active prefix" = .ok si)
    (ownerRow : v.sections[si]? = some sh)
    (caps : (decide ((rows.length+1)*v.format.dynamic.size ≤ dyn.len) &&
      decide ((rows.length+1)*v.format.dynamic.size ≤ sh.file.len)) = true)
    (link : v.sections[sh.link]? = some pool) (stringTable : (pool.kind == 3 && pool.file.within bs.size) = true)
    (strtab : rows.filter (fun s => s.1 == 5) = [(5,s5)])
    (strsz : rows.filter (fun s => s.1 == 10) = [(10,s10)])
    (resolver : v.backingWith bs.size pg (v.format.read (s5.bytes bs) 0 s5.len) (v.format.read (s10.bytes bs) 0 s10.len) = .ok rt)
    (unversioned : rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) = false) :
    contents (select bs.size) bs = .ok ((v.format,rows.filterMap fun (tag,w) =>
      if tag == 1 then some (⟨false,w,⟨rt.bytes bs⟩,⟨pool.file.bytes bs⟩⟩ : Site) else none),none) := by
  unfold select
  unfold dynamicShape at idx
  simp only [contents_bind,headerRead,ok_bind_value,pure_bind,contents_lift,first,backing,contents_guard,geometry,
    need,if_true,r,idx,ownerRow,caps,link,stringTable,strtab,strsz,scalar,contents_fetch,
    contents_pure,resolver,unversioned,Bool.false_eq_true,if_false]
end VersionWord.Joint
