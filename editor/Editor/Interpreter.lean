import Editor.Dynamic
import Editor.Section

namespace Editor.Interpreter

open Header (Area Entry)
abbrev Table := Section.Table
abbrev E := Except String
abbrev Site := Section.Site
abbrev rows := Section.rows
abbrev site (src : ByteArray) := Section.site src ".interp".toUTF8

def counted (bytes : ByteArray) := bytes.extract 0 (bytes.size-1)

/-- Upstream compares sh_size−1 bytes, including any interior NUL. -/
def named (src : ByteArray) : E ByteArray := do
  return counted ((← site src).entry.file.bytes src)

/-- The output of printf("%s") stops at an interior NUL in the counted name. -/
def printName (src : ByteArray) : E ByteArray := do
  StringPool.lookup ((← named src).push 0) 0

def firstInterp (table : Table) : E Entry :=
  (table.2.find? (·.kind == 3)).elim (.error "missing PT_INTERP") .ok

private def kernelPath (bytes : ByteArray) : E ByteArray := do
  unless 2 ≤ bytes.size && bytes.size ≤ 4096 && bytes.data.back? == some 0 do
    throw "invalid Linux interpreter pathname"
  StringPool.lookup bytes 0

/-- First PT_INTERP in file order, with Linux pathname length and final-NUL checks. -/
def runtime (src : ByteArray) : E ByteArray := do
  let p ← firstInterp (← rows src true)
  kernelPath (p.file.bytes src)

private def apart (x y : Area) : Bool := x.stop ≤ y.pos || y.stop ≤ x.pos

/-- The registered name is addressed by PT_INTERP.p_vaddr. Elect its own readable
    LOAD, then verify that the effective page mappings really provide that file range. -/
def mappedOffset (progs : Table) (p : Entry) : E Nat := do
  let some r := progs.2.find? (fun l => l.kind == 1 && l.info &&& 4 == 4 &&
    l.va ≤ p.va && p.va+p.file.len ≤ l.va+l.file.len) | throw "unbacked interpreter address"
  let offset := r.file.pos+(p.va-r.va)
  unless p.file.len > 0 && Header.pageSizes.all (fun page =>
    if Header.compatible progs.2 page then Header.filePagesWith progs.2 page (fun flags => flags &&& 4 != 0) offset p.va p.file.len
    else page != 4096) do throw "ambiguous interpreter page mapping"
  return offset

/-- Read through the first NUL in the mapped PT_INTERP pathname field. -/
def mappedName (src : ByteArray) : E ByteArray := do
  let t ← rows src true
  let p ← firstInterp t
  let offset ← mappedOffset t p
  StringPool.lookup ((Area.mk offset p.file.len).bytes src) 0

def coherent (s : Site) (progs : Table) (p : Entry) : Bool :=
  s.entry.kind == 1 && s.entry.va == p.va && s.entry.file.pos == p.file.pos &&
  s.entry.file.len == p.file.len && (mappedOffset progs p).toOption == some p.file.pos &&
  progs.2.all (fun r => r.kind != 3 || r.base == p.base)

private def sectionFields (src : ByteArray) (s : Site) (va : Nat) (raw : ByteArray) (held : List Area := []) : E Header.Writes := do
  let some index := s.table.2.findIdx? (·.base == s.entry.base) | throw "missing elected section"
  Dynamic.sectionSymbolFields src s.table.2 s.entry index va raw.size held (some raw)

def available (src : ByteArray) (s : Site) (progs : Table) (path : ByteArray) : Bool :=
  let a := s.entry.file
  path.size > 0 && path.size+1 ≤ 4096 && a.len == path.size+1 &&
  a.stop ≤ src.size && !path.data.contains 0 &&
  Header.directoryFree src a.pos a.len && apart s.names a &&
  s.table.2.all (fun r => r.base == s.entry.base || r.kind == 8 || !r.file.overlaps a) &&
  progs.2.all (fun r => r.kind == 1 || r.kind == 3 || !r.file.overlaps a) &&
  (Dynamic.protectedMemory src progs.2 s.table.2).any (fun rs => (Header.fileReaders progs.2 rs).all (!a.overlaps ·)) &&
  (sectionFields src s s.entry.va (path.push 0)).toOption == some []

/-- Each reader reopens the candidate ELF and selects its own coordinates. -/
def Reads (out path : ByteArray) := named out = .ok path ∧ printName out = .ok path ∧
  runtime out = .ok path ∧ mappedName out = .ok path

private instance (a : E ByteArray) (v : ByteArray) : Decidable (a = .ok v) :=
  match a with
  | .ok x => decidable_of_iff (x = v) ⟨congrArg Except.ok,Except.ok.inj⟩
  | .error _ => .isFalse (by intro h; cases h)

private def validate (out path : ByteArray) : E { b // Reads b path } := do
  letI : Decidable (Reads out path) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  if h : Reads out path then return ⟨out,h⟩
  else throw "inconsistent emitted interpreter readings"

/-- PT_PHDR denotes the program table being edited. Every other foreign program
    payload, file-backed section or enrolled object retains its bytes. -/
private def owners (s : Site) (ps : Table) (p : Entry) (observed : List Area) (tableWord : Bool) :=
  observed ++ (s.table.2.toList.filter (fun r =>
    r.kind != 8 && (tableWord || r.base != s.entry.base))).map (·.file) ++
    (ps.2.toList.filter (fun r => r.kind != 1 && (tableWord || r.base != p.base) &&
      !(tableWord && r.kind == 6 && r.file == ps.1))).map (·.file)

/-- The earliest overlapping owner sets the first byte that must remain intact. -/
private def privatePrefix (old : Area) (claimed : List Area) : Nat :=
  claimed.foldl (fun n a => if old.overlaps a then min n (a.pos-old.pos) else n) old.len

/-- Resize at the elected file/VA pair. Metadata describing the same bytes is
    assigned together. Only changing fields consume permissions. -/
private def resizedAt (src path : ByteArray) (s : Site) (p load : Entry)
    (pos va free : Nat) (storage claimed symbolHeld : List Area) (extension : Header.Writes) : E { b // Reads b path } := do
  let raw := path.push 0
  let q := s.entry
  let old := q.file
  let f := Header.format src
  unless pos+raw.size ≤ f.limit && va+raw.size ≤ f.limit do
    throw "interpreter address exceeds ELF word"
  -- System V leaves p_paddr unspecified. Retain it when a move's physical
  -- translation cannot be represented; the file and virtual ranges still must fit.
  let owner := if va == p.va then p else load
  let physical := fun (r : Entry) => f.read src (r.base+f.physical) f.width
  let affine := (← physical owner)+(va-owner.va)
  let pa ← if affine < f.limit then pure affine else physical p
  let sec := f.putWord q.base
  let seg := f.putWord p.base
  let fields := [sec (f.rowAddress false) va, sec (f.rowOffset false) pos, sec (f.rowSize false) raw.size,
    seg (f.rowOffset true) pos, seg (f.rowAddress true) va, seg f.physical pa,
    seg (f.rowSize true) raw.size, seg f.memorySize raw.size] ++ extension
  let writes := fields.filter fun (i,v) => src.extract i (i+v.size) != v
  unless Header.preserves src claimed writes do throw "interpreter metadata has another reader"
  let clear := if pos == old.pos then free-raw.size else free
  let start := if pos == old.pos then pos+raw.size else old.pos
  let body : Header.Writes := [(start,⟨Array.replicate clear 0⟩),(pos,raw)]
  unless Header.preserves src storage body do throw "interpreter storage has another reader"
  let syms ← sectionFields src s va raw symbolHeld
  let staged := Header.emit src syms
  let values := syms.map fun (i,b) => Area.mk i b.size
  unless Header.preserves staged values (writes ++ body) do throw "symbol disagrees with interpreter assignment"
  let out := Header.emit staged (writes ++ body)
  validate out path

def resize (src path : ByteArray) (s : Site) (ps : Table) (p : Entry) (pageSize : Option Nat := none) (keepOld := false) : E { b // Reads b path } := do
  let q := s.entry
  let old := q.file
  let len := path.size+1
  let f := Header.format src
  let metadata : List Area := [⟨0,f.headerSize⟩,ps.1,s.table.1]
  unless 0 < path.size && len ≤ 4096 && !path.data.contains 0 && q.kind == 1 &&
    old.len ≤ 4096 && ps.2.all (fun r => r.kind != 3 || r.base == p.base) &&
    f.headerSize ≤ ps.1.pos && f.headerSize ≤ s.table.1.pos && !ps.1.overlaps s.table.1 do throw "unsupported interpreter resize"
  let some support := Dynamic.memorySupport src ps.2 s.table.2 | throw "uninspected interpreter memory readers"
  let memory := support.ranges
  let spans := (if keepOld then [old] else []) ++ Header.fileReaders ps.2 memory
  let storage := metadata ++ owners s ps p spans false
  let free := privatePrefix old storage
  let claimed := owners s ps p spans true
  let symbolHeld := spans ++ metadata ++ (ps.2.toList.filter (·.kind != 1)).map (·.file)
  let load := ps.2.find? fun l => l.kind == 1 && l.info &&& 4 != 0 && l.va ≤ q.va &&
    q.va+len ≤ l.va+l.file.len && l.file.pos+(q.va-l.va) == old.pos
  if let some l := load then
    -- Existing LOAD backing can include unused bytes after the old section.
    if (src.extract old.stop (old.pos+len)).data.all (· == 0) then
      if let .ok b := resizedAt src path s p l old.pos q.va free storage claimed symbolHeld [] then return b
  for stay in [true,false] do
    for l in ps.2 do
      let minimum := if stay then 0 else
        l.file.pos+(Header.firstFree memory (l.va+l.extent) q.alignment len-l.va)
      let some tail := Header.readableTail? src ps.2 s.table.2 metadata q l len stay minimum | continue
      let added := if stay then tail.memory else ⟨tail.va,len⟩
      unless memory.all (!added.overlaps ·) do continue
      unless tail.va % (max 1 p.alignment) == tail.pos % (max 1 p.alignment) do continue
      if let .ok b := resizedAt src path s p l tail.pos tail.va free storage claimed symbolHeld tail.writes then return b
  try
    let (pos,va,writes) ← Dynamic.freshPlace src (path.push 0) ps.2 s.table.2 metadata support claimed q.alignment pageSize
    unless Header.preserves src claimed writes do throw "interpreter placement changes observed storage"
    let staged := Header.emit src writes
    let after ← rows staged true
    let ph ← firstInterp after
    let some l := after.2.find? (fun l => l.kind == 1 && l.file.covers ⟨pos,len⟩ &&
      l.va+(pos-l.file.pos) == va) | throw "unbacked allocated interpreter"
    unless va % (max 1 p.alignment) == pos % (max 1 p.alignment) do throw "unsupported interpreter alignment"
    resizedAt staged path s ph l pos va free storage claimed (after.1 :: symbolHeld ++ (after.2.toList.filter (·.kind != 1)).map (·.file)) []
  catch _ => throw "no private LOAD-backed interpreter range"

/-- Set the pathname jointly for the named section, the Linux kernel and the mapped
    loader name. An equal private field needs no table changes; other shapes use resize. -/
def set (src path : ByteArray) (pageSize : Option Nat := none) (keepOld := false) : E ByteArray := do
  let s ← site src
  let t ← rows src true
  let p ← firstInterp t
  if s.entry.file.len != path.size+1 then return (← resize src path s t p pageSize keepOld).val
  unless coherent s t p do throw "inconsistent interpreter section, program, or LOAD mapping"
  let old := s.entry.file.bytes src
  if counted old = path then
    if (← kernelPath old) == path then return src
    throw "inconsistent Linux interpreter pathname"
  if keepOld || !available src s t path then return (← resize src path s t p pageSize keepOld).val
  let raw := path.push 0
  return raw.copySlice 0 src s.entry.file.pos raw.size

/-- A successful changed-size public SET re-elects all four requested observations. -/
theorem changed_size_reads {src path out : ByteArray} {s : Site} {pageSize : Option Nat}
    (selected : site src = .ok s) (width : s.entry.file.len ≠ path.size+1)
    (done_ : set src path pageSize = .ok out) : Reads out path := by
  cases ht : rows src true with
  | error => simp [set,selected,ht,bind,Except.bind] at done_
  | ok t =>
    cases hp : firstInterp t with
    | error => simp [set,selected,ht,hp,bind,Except.bind] at done_
    | ok p =>
      cases hr : resize src path s t p pageSize with
      | error => simp [set,selected,ht,hp,width,hr,bind,Except.bind] at done_
      | ok b =>
        simp [set,selected,ht,hp,width,hr,bind,Except.bind,pure,Except.pure] at done_
        exact done_ ▸ b.property

private theorem middle (pre raw post : ByteArray) :
    (pre ++ raw ++ post).extract pre.size (pre.size+raw.size) = raw := by
  rw [← ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

private theorem counted_path (path : ByteArray) : counted (path.push 0) = path := by
  apply ByteArray.ext
  simp only [counted,ByteArray.data_extract,Array.size_push,Nat.add_sub_cancel,ByteArray.data_push,
    ← ByteArray.size_data,Array.extract_push_of_le (Nat.le_refl _),Array.extract_size]

/-- Original-file election, capacity and ownership suffice for the actual public setter.
    Both names, stdout and both tables are read again from the single emitted file. -/
theorem changed_equal_width (src path : ByteArray) (s : Site) (t : Table) (p : Entry)
    (selected : site src = .ok s) (programs : rows src true = .ok t)
    (first : firstInterp t = .ok p) (mapped : coherent s t p = true)
    (capacity : available src s t path = true) (changed : counted (s.entry.file.bytes src) ≠ path) (pageSize : Option Nat := none) :
    ∃ out, set src path pageSize = .ok out ∧ named out = .ok path ∧ printName out = .ok path ∧
      runtime out = .ok path ∧ mappedName out = .ok path ∧ Header.readDirectory out = Header.readDirectory src ∧
      Header.directory out = Header.directory src := by
  have facts := capacity
  simp only [available,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',
    apart,Bool.or_eq_true,and_assoc] at facts
  obtain ⟨positive,limit,width,bound,noNul,free,names,_,_,_⟩ := facts
  have clean : 0 ∉ path.data := by simpa using noNul
  have fit : s.entry.file.pos+(path.push 0).size ≤ src.size := by
    simpa [Area.stop,width,ByteArray.size_push] using bound
  obtain ⟨pre,old,post,hpre,hold,rfl,emitted⟩ := Header.splitWrite src (path.push 0) s.entry.file.pos fit
  have hw : old.size = s.entry.file.len := by rw [hold,ByteArray.size_push,width]
  have free' := free
  rw [← hpre,← hw] at free'
  have f := Section.site_frame ".interp".toUTF8 pre old (path.push 0) post s hold.symm free' selected
    (by simpa [hpre,hw,Area.stop] using names)
  have g := (Section.rows_frame pre old (path.push 0) post hold.symm free' true).trans programs
  have seg : s.entry.file.bytes (pre ++ path.push 0 ++ post) = path.push 0 := by
    simpa only [Area.bytes,Area.stop,← hpre,← hw,hold] using middle pre (path.push 0) post
  have eqs := mapped
  simp only [coherent,Bool.and_eq_true,beq_iff_eq,and_assoc] at eqs
  obtain ⟨_,_,posEq,lenEq,offset,_⟩ := eqs
  have ho : mappedOffset t p = .ok p.file.pos := by
    cases e : mappedOffset t p <;> simp_all [Except.toOption]
  have pseg : p.file.bytes (pre ++ path.push 0 ++ post) = path.push 0 := by
    simpa only [Area.bytes,Area.stop,← posEq,← lenEq] using seg
  have zeroRead : StringPool.lookup (path.push 0) 0 = .ok path := by
    simpa using StringPool.allocated .empty path clean
  have kr : kernelPath (path.push 0) = .ok path := by
    have lo : 2 ≤ path.size+1 := by omega
    simp [kernelPath,ByteArray.size_push,lo,limit,zeroRead]
  refine ⟨pre ++ path.push 0 ++ post, ?_, ?_, ?_, ?_, ?_,
    Header.directoryFrame false _ _ _ _ hold.symm free', Header.directory_replace _ _ _ _ hold.symm free'⟩
  · simp [set,selected,programs,first,width,mapped,changed,capacity,emitted,bind,Except.bind,pure,Except.pure]
  · simp [named,f,seg,counted_path,bind,Except.bind,pure,Except.pure]
  · simp [printName,named,f,seg,counted_path,zeroRead,bind,Except.bind,pure,Except.pure]
  · simp [runtime,g,first,pseg,kr,bind,Except.bind]
  · simp [mappedName,g,first,ho,pseg,zeroRead,bind,Except.bind]

end Editor.Interpreter
