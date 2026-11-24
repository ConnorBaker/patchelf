import FileReading
open Editor Header Dynamic Acquisition FileReading
open private Image image Row Row.operand Image.ss Image.ps Image.metadata Image.load Image.strtab Image.pointer Image.length Image.pool Image.placementReads tailPool? poolFields place from Editor.Dynamic
open Std.Rco.HasRcoIntersection (intersection)
namespace TailGrowth

/-- The wheels' first LOAD begins at zero in both units; its current end is the
first available virtual and file address for the complete enlarged pool. -/
def space (src : ByteArray) (ps ss : Array Entry) (metadata : List Area) (st l : Entry) (n : Nat) : Bool :=
  let p := l.file.stop
  let ext : Area := ⟨p,n⟩
  l.kind == 1 && l.file.pos == 0 && l.va == 0 && l.file.len == l.extent &&
    0 < l.file.len && l.info &&& 4 != 0 && st.alignment == 1 && 0 < n &&
    p+n ≤ src.size && p+n < (format src).limit && (p-1)/4096 == (p+n-1)/4096 &&
    (ext.bytes src).data.all (· == 0) && metadata.all (!·.overlaps ext) &&
    ss.all (fun s => if s.kind == 8 then !ext.overlaps ⟨s.va,s.extent⟩ else !s.file.overlaps ext) &&
    ps.all (fun t => t.base == l.base || (!t.file.overlaps ext && !ext.overlaps ⟨t.va,t.extent⟩)) &&
    (ps.find? (fun t => t.kind == 1 && t.info &&& 4 != 0 && t.file.covers st.file &&
        t.va+(st.file.pos-t.file.pos) == st.va)).any (fun t => t.base == l.base && t.info == l.info) &&
    pageSizes.all (fun page =>
      let original := compatible ps page && filePagesWith ps page (· == l.info) st.file.pos st.va st.file.len
      if original then filePagesWith ps page (· == l.info) p p n else page != 4096)

def tail (f : Format) (l : Entry) (n : Nat) : Tail :=
  let p := l.file.stop
  ⟨p,p,⟨p,n⟩,[f.putWord l.base (f.rowSize true) (p+n), f.putWord l.base f.memorySize (p+n)]⟩

theorem tailFromRoom {src ps ss md st l n} (room : space src ps ss md st l n = true) :
    readableTail? src ps ss md st l n false l.file.stop true false true =
    some (tail (format src) l n) := by
  simp only [space,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,bne_iff_ne,and_assoc] at room
  obtain ⟨kind,origin,va,filemem,pos,ro,align,grow,fit,limit,page,zero,frame,sections,programs,owner,pages⟩ := room
  let eligible := fun (t : Entry) => t.kind == 1 && t.info &&& 4 != 0 && t.file.covers st.file && t.va+(st.file.pos-t.file.pos) == st.va
  cases h : ps.find? eligible with
  | none => change (ps.find? eligible).any _ = true at owner; simp [h] at owner
  | some o =>
    change (ps.find? eligible).any _ = true at owner
    have flags : o.info = l.info := by simpa [h] using (Bool.and_eq_true_iff.mp (show (o.base == l.base && o.info == l.info) = true by simpa [h] using owner)).2
    simp only [Area.stop,origin,Nat.zero_add] at fit limit page zero frame sections programs pages ⊢
    have nonempty : l.file.len < l.file.len+n := by omega
    simp [eligible] at h
    simp at zero pages
    simp [readableTail?,tail,Area.stop,origin,va,kind,filemem.symm,pos,ro,align,fit,limit,Nat.le_of_lt limit,
      Nat.mod_one,nonempty,zero,frame,sections,programs,page,h,flags,guard,bind,Option.bind]

    rw [ite_eq_left pages]


/-- When the old slot lies inside the original LOAD, nonzero occupied padding
immediately after the old spelling rules out trying that slot first. -/
theorem stayBlocked {src ps ss md st l n minimum append}
    (inside : l.file.covers ⟨st.file.pos,n⟩ = true)
    (used : ((Area.mk st.file.stop (st.file.pos+n-st.file.stop)).bytes src).data.all (· == 0) = false) :
    readableTail? src ps ss md st l n true minimum true append true = none := by
  simp [readableTail?,inside,guard,bind,Option.bind]
  repeat' split <;> simp_all

def occupied (l : Entry) (rs spans : List Area) : List Area :=
  let aliases := spans.filterMap fun a =>
    let ⟨lo,hi⟩ := intersection (l.file.stop...(l.file.stop+4096)) (a.pos...a.stop)
    if lo < hi then some (Area.mk (l.va+(lo-l.file.pos)) (hi-lo)) else none
  unionAreas (aliases ++ rs)

theorem freeAt (rs : List Area) (p n : Nat) (free : rs.all (!·.overlaps ⟨p,n⟩)) :
    firstFree rs p 1 n = p := by
  simp only [firstFree,Nat.max_self,Nat.add_one_sub_one,Nat.div_one,Nat.mul_one]
  induction rs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff,Bool.not_eq_true'] at free
    simp [List.foldl_cons,free.1,ih free.2]

def moved (f : Format) (l : Entry) (pool : ByteArray) (fields : Writes) : Writes :=
  (l.file.stop,pool) :: (tail f l pool.size).writes ++ fields

theorem chosenMove {v : Image} {src pool : ByteArray} {memory : MemorySupport} {spans : List Area} {fields : Writes}
    (growth : pool.size ≠ (Image.pool v).size)
    (room : space src (Image.ps v) (Image.ss v) (Image.metadata v) (Image.strtab v) (Image.load v) pool.size)
    (inside : (Image.load v).file.covers ⟨(Image.strtab v).file.pos,pool.size⟩)
    (used : ((Area.mk (Image.strtab v).file.stop ((Image.strtab v).file.pos+pool.size-(Image.strtab v).file.stop)).bytes src).data.all (· == 0) = false)
    (free : (occupied (Image.load v) memory.ranges spans).all (!·.overlaps ⟨(Image.load v).file.stop,pool.size⟩))
    (symbols : poolFields v src (Image.load v).file.stop (Image.load v).file.stop pool.size = .ok fields)
    (permit : preserves src spans (moved (format src) (Image.load v) pool fields)) :
    place v src pool page (some (memory,spans)) false = .ok (moved (format src) (Image.load v) pool fields) := by
  have law := tailFromRoom room
  let l := Image.load v; let st := Image.strtab v
  have props : l.file.pos=0 ∧ l.va=0 ∧ l.file.len=l.extent ∧ st.alignment=1 ∧
      l.file.stop+pool.size<(format src).limit ∧ l.file.stop<src.size := by
    simp only [space,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at room
    dsimp [l,st]; omega
  obtain ⟨origin,va,filemem,align,limit,beforeEOF⟩ := props
  have stopped : tailPool? v src pool memory.ranges spans l true = none := by
    have rejected := stayBlocked (ps:=Image.ps v) (ss:=Image.ss v) (md:=Image.metadata v)
      (minimum:=l.file.pos+l.extent) (append:=false) inside used
    dsimp only [l] at rejected
    simp [tailPool?,l,guard,bind,Option.bind,rejected]
  have first := freeAt _ _ _ free
  have pick : l.file.pos + (firstFree (occupied l memory.ranges spans) (l.va+l.extent) st.alignment pool.size-l.va) = l.file.stop := by
    change firstFree (occupied l memory.ranges spans) l.file.stop 1 pool.size = l.file.stop at first
    simpa only [origin,va,←filemem,align,Area.stop,Nat.zero_add,Nat.sub_zero] using first
  have available : tailPool? v src pool memory.ranges spans l false = some (moved (format src) l pool fields) := by
    change readableTail? src (Image.ps v) (Image.ss v) (Image.metadata v) st l pool.size false l.file.stop true false true = _ at law
    have noEnd : (l.file.stop == src.size) = false := by simp [Nat.ne_of_lt beforeEOF]
    dsimp only [occupied] at pick
    dsimp only [l,st] at noEnd law limit pick ⊢
    simp [tailPool?,noEnd,pick,law,tail,limit,symbols,moved,Except.toOption,guard,bind,Option.bind]
  change place v src pool page (some (memory,spans)) false = _
  dsimp only [l] at stopped available
  simp [place,growth,stopped,available,permit,bind,Except.bind,guard,pure,Except.pure]


def fromRoom (v : Image) (src pool : ByteArray) (m : MemorySupport) (spans : List Area) :
    Option {ws : Writes // place v src pool none (some (m,spans)) false = .ok ws} := do
  let l := Image.load v
  let st := Image.strtab v
  let ⟨growth⟩ ← verified (pool.size ≠ (Image.pool v).size)
  let ⟨room⟩ ← verified (space src (Image.ps v) (Image.ss v) (Image.metadata v) st l pool.size = true)
  let ⟨inside⟩ ← verified (l.file.covers ⟨st.file.pos,pool.size⟩ = true)
  let ⟨used⟩ ← verified (((Area.mk st.file.stop (st.file.pos+pool.size-st.file.stop)).bytes src).data.all (· == 0) = false)
  let ⟨free⟩ ← verified ((occupied l m.ranges spans).all (!·.overlaps ⟨l.file.stop,pool.size⟩) = true)
  let ⟨fields,hs⟩ ← (witness (poolFields v src l.file.stop l.file.stop pool.size)).toOption
  let ⟨permit⟩ ← verified (preserves src spans (moved (format src) l pool fields) = true)
  return ⟨_,chosenMove growth room inside used free hs permit⟩

end TailGrowth
