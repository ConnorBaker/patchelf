import SourceStage

namespace Patchelf.Research.SourceStage
open Elf ClassView ProductionInsertion

abbrev le64 : Format := ⟨true,false⟩
abbrev Fields := Slot → Nat

def segmentAt (f : Format) (base : Nat) (p : Fields) : Segment :=
  let flags := f.program.locate .flags base
  ⟨p .kind, ⟨p .offset,p .fileSize⟩,p .flags,flags.pos + f.digit flags.len 0⟩

def sectionAt (s : Fields) : ClassView.Section :=
  ⟨s .name,s .kind,⟨s .offset,s .fileSize⟩,s .address,s .link⟩

def tabulate (n : Nat) (row : Nat → α) := ((List.range n).map row).toArray

def metadata (h : Fields) (prog sec : Nat → Fields) : View :=
  ⟨le64,h .kind,h .shstrndx,⟨0,le64.header.size⟩,⟨h .phoff,h .phnum*h .phentsize⟩,
   ⟨h .shoff,h .shnum*h .shentsize⟩,tabulate (h .shnum) (fun i => sectionAt (sec i)),
   tabulate (h .phnum) (fun i => segmentAt le64 (h .phoff+i*h .phentsize) (prog i))⟩

private theorem listRows (indices : List Nat) (step : Nat → Array α → Except String (ForInStep (Array α)))
    (row : Nat → α) (acc : Array α) (law : ∀ i ∈ indices, ∀ a, step i a = .ok (.yield (a.push (row i)))) :
    forIn indices acc step = .ok (acc ++ (indices.map row).toArray) := by
  induction indices generalizing acc with
  | nil => simp; rfl
  | cons i rest ih =>
    simp only [List.forIn_cons,law i (by simp),bind,Except.bind]
    rw [ih _ (fun j hj => law j (by simp [hj]))]
    simp

private theorem rangeRows (n : Nat) (step : Nat → Array α → Except String (ForInStep (Array α)))
    (row : Nat → α) (law : ∀ i < n, ∀ a, step i a = .ok (.yield (a.push (row i)))) :
    forIn [:n] #[] step = .ok (tabulate n row) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,← List.range_eq_range']
  simpa [tabulate] using listRows (List.range n) step row #[] (fun i hi => law i (List.mem_range.mp hi))

structure HeaderFits (size : Nat) (h : Fields) : Prop where
  sizeFit : le64.header.size ≤ size
  kind : h .kind = 2 ∨ h .kind = 3
  ver : h .version = 1
  eh : h .ehsize = le64.header.size
  ph : h .phentsize = le64.program.size
  sh : h .shentsize = le64.sectionTable.size
  names : h .shstrndx < h .shnum
  pht : h .phoff+h .phnum*h .phentsize ≤ size
  sht : h .shoff+h .shnum*h .shentsize ≤ size

theorem view_of_fields (b : ByteArray) (h : Fields) (prog sec : Nat → Fields)
    (magic : b.extract 0 4 = Layout.magic) (cls : b[4]? = some 2) (ord : b[5]? = some 1)
    (ver : b[6]? = some 1) (header : le64.field b le64.header 0 = h) (fits : HeaderFits b.size h)
    (ph : ∀ i < h .phnum, le64.field b le64.program (h .phoff+i*h .phentsize) = prog i)
    (sh : ∀ i < h .shnum, le64.field b le64.sectionTable (h .shoff+i*h .shentsize) = sec i)
    (inside : ∀ i < h .shnum, sec i .kind = 8 ∨ sec i .offset+sec i .fileSize ≤ b.size) :
    view b = .ok (metadata h prog sec) := by
  have kind : (h .kind == 2 || h .kind == 3) = true := by rcases fits.kind with a|a <;> simp [a]
  have em : (Layout.magic == Layout.magic) = true := by decide
  have e1 : ((1 : UInt8) == 2) = false := by decide
  have e2 : ((2 : UInt8) == 1) = false := by decide
  have bounds : (h .ehsize == le64.header.size && h .phentsize == le64.program.size &&
        h .shentsize == le64.sectionTable.size && decide (h .shstrndx < h .shnum) &&
        decide (h .phoff+h .phnum*h .phentsize ≤ b.size) &&
        decide (h .shoff+h .shnum*h .shentsize ≤ b.size)) = true := by
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨fits.eh,fits.ph⟩,fits.sh⟩,fits.names⟩,fits.pht⟩,fits.sht⟩
  unfold view
  simp only [magic,cls,ord,ver,em,e1,e2,beq_self_eq_true,Bool.and_self,Bool.false_or,Bool.true_or,
    ite_true,pure_bind]
  simp only [if_pos fits.sizeFit,header,kind,fits.ver,beq_self_eq_true,Bool.and_self,
    ite_true,bounds]
  have finish {α β : Type} (k : Except String α) (rest : α → Except String β) (a : α)
      (want : β) (first : k = .ok a) (next : rest a = .ok want) :
      (k >>= rest) = .ok want := by rw [first]; exact next
  apply finish
  · apply rangeRows (row := fun i => segmentAt le64 (h .phoff+i*h .phentsize) (prog i))
    intro i hi acc
    rw [ph i hi]
    rfl
  · apply finish
    · apply rangeRows (row := fun i => sectionAt (sec i))
      intro i hi acc
      rw [sh i hi]
      rcases inside i hi with tag|fit
      · simp [tag,sectionAt]; rfl
      · simp [Span.within,fit,sectionAt]; rfl
    · rfl

abbrev sourceHeader (src : ByteArray) := le64.field src le64.header 0
abbrev pbase (src : ByteArray) (i : Nat) := sourceHeader src .phoff+i*sourceHeader src .phentsize
abbrev sbase (src : ByteArray) (i : Nat) := sourceHeader src .shoff+i*sourceHeader src .shentsize
def planned (v : View) (src : ByteArray) (p : PathPlacement) (schema : Schema) (base : Nat) (slot : Slot) :=
  readEdits src le64 (p.assignments v) (schema.locate slot base)
abbrev programs (v : View) (src : ByteArray) (p : PathPlacement) (i : Nat) :=
  planned v src p le64.program (pbase src i)
abbrev sections (v : View) (src : ByteArray) (p : PathPlacement) (i : Nat) :=
  planned v src p le64.sectionTable (sbase src i)
abbrev stagedView (v : View) (src : ByteArray) (p : PathPlacement) :=
  metadata (sourceHeader src) (programs v src p) (sections v src p)

structure Geometry (v : View) (src : ByteArray) (p : PathPlacement) : Prop where
  format : v.format = le64
  magic : src.extract 0 4 = Layout.magic
  cls : src[4]? = some 2
  order : src[5]? = some 1
  ver : src[6]? = some 1
  headerFits : HeaderFits src.size (sourceHeader src)
  afterHeader : ∀ a ∈ p.assignments v, 64 ≤ a.span.pos
  phCompatible : ∀ i < sourceHeader src .phnum, ∀ slot a, a ∈ p.assignments v →
    compatible a (le64.program.locate slot (pbase src i))
  shCompatible : ∀ i < sourceHeader src .shnum, ∀ slot a, a ∈ p.assignments v →
    compatible a (le64.sectionTable.locate slot (sbase src i))
  fileBounds : ∀ i < sourceHeader src .shnum, let s := sections v src p i
    s .kind = 8 ∨ s .offset+s .fileSize ≤ src.size

structure StageReads (v : View) (src : ByteArray) (p : PathPlacement) (out : ByteArray) : Prop where
  size : out.size = src.size
  magic : out.extract 0 4 = Layout.magic
  cls : out[4]? = some 2
  order : out[5]? = some 1
  ver : out[6]? = some 1
  header : le64.field out le64.header 0 = sourceHeader src
  ph : ∀ i < sourceHeader src .phnum, le64.field out le64.program (pbase src i) = programs v src p i
  sh : ∀ i < sourceHeader src .shnum, le64.field out le64.sectionTable (sbase src i) = sections v src p i
  parsed : view out = .ok (stagedView v src p)

private theorem locateEnd (schema : Schema) (slot : Slot) (base : Nat) :
    (schema.locate slot base).pos + (schema.locate slot base).len ≤ base + schema.size := by
  induction schema generalizing base with
  | nil => simp [Schema.locate,Schema.size]
  | cons entry tail ih =>
    rcases entry with ⟨label,width⟩
    by_cases same : (label == slot) = true
    · simp [Schema.locate,same,Schema.size]
    · simpa [Schema.locate,same,Schema.size,Nat.add_assoc] using ih (base+width)

theorem staged_reads (v : View) (src : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (payload : ByteArray) (free : FreeOwners v src p.ds)
    (fits : ∀ a ∈ p.assignments v, ClassWrites.Fits a.schema a.base src.size a.slot a.value)
    (g : Geometry v src p) :
    ∃ out, originalStage v src p pool payload = .ok out ∧ StageReads v src p out := by
  obtain ⟨out,built,size,queried,frame⟩ := original_effect v src p pool payload free fits
  rw [g.format] at queried
  have byte (j : Nat) (hj : j < 64) : out[j]? = src[j]? :=
    frame j (fun a ha => Or.inl (Nat.lt_of_lt_of_le hj (g.afterHeader a ha)))
  have room : 64 ≤ src.size := g.headerFits.sizeFit
  have magic : out.extract 0 4 = Layout.magic := by
    rw [←g.magic]
    apply (ByteArray.extract_eq_extract_iff_getElem (show 0+4 ≤ out.size by omega) (show 0+4 ≤ src.size by omega)).2
    intro i hi
    simpa [getElem?_pos out i (by omega),getElem?_pos src i (by omega)] using byte i (by omega)
  have cls := (byte 4 (by decide)).trans g.cls
  have ord := (byte 5 (by decide)).trans g.order
  have ver := (byte 6 (by decide)).trans g.ver
  have hd : le64.field out le64.header 0 = sourceHeader src := by
    funext slot
    apply read_frame
    intro j hj
    have limit : (le64.header.locate slot 0).pos + (le64.header.locate slot 0).len ≤ 64 :=
      locateEnd le64.header slot 0
    apply byte
    omega
  have ph (i : Nat) (hi : i < sourceHeader src .phnum) :
      le64.field out le64.program (pbase src i) = programs v src p i := by
    funext slot
    exact queried _ (g.phCompatible i hi slot)
  have sh (i : Nat) (hi : i < sourceHeader src .shnum) :
      le64.field out le64.sectionTable (sbase src i) = sections v src p i := by
    funext slot
    exact queried _ (g.shCompatible i hi slot)
  exact ⟨out,built,size,magic,cls,ord,ver,hd,ph,sh,
    view_of_fields out _ _ _ magic cls ord ver hd (size ▸ g.headerFits) ph sh
      (fun i hi => size ▸ g.fileBounds i hi)⟩
