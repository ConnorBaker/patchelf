import Patchelf.Elf.StoredNeeded
open Patchelf.Elf
set_option linter.unusedSimpArgs false
namespace Patchelf.Elf.ClassView.DormantFrame

def overrideMemory (p : Format → Nat → Slot → Nat) (memory : Format → Nat → Nat) :=
  fun f base slot => if slot == .memorySize then memory f base else p f base slot

theorem viewTables_overrideMemory (hdr : ByteArray) (size : Nat)
    (p s : Format → Nat → Slot → Nat) (memory : Format → Nat → Nat) :
    viewTables hdr size (overrideMemory p memory) s = viewTables hdr size p s := by
  have h₁ : (Slot.kind == Slot.memorySize) = false := rfl
  have h₂ : (Slot.offset == Slot.memorySize) = false := rfl
  have h₃ : (Slot.fileSize == Slot.memorySize) = false := rfl
  have h₄ : (Slot.flags == Slot.memorySize) = false := rfl
  simp [viewTables, overrideMemory, h₁, h₂, h₃, h₄]
private theorem fold_same (xs : List Nat) (f g : Nat → Nat → Nat) (acc : Nat)
    (h : ∀ i ∈ xs, ∀ a, f a i = g a i) : xs.foldl f acc = xs.foldl g acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih _ (fun i hi => h i (by simp [hi]))

theorem read_congr (f : Format) (a b : ByteArray) (pos width : Nat)
    (h : ∀ j, j < width → a[pos+j]? = b[pos+j]?) :
    f.read a pos width = f.read b pos width := by
  simp only [Format.read]
  simp
  apply fold_same
  intro i hi acc
  have hi : i < width := by simpa using hi
  have hd : f.digit width (width-1-i) < width := by
    simp only [Format.digit]
    split <;> omega
  rw [h _ hd]
private theorem loop_congr {m : Type → Type} [Monad m] {α β : Type} (xs : List α) (x : β)
    (f g : α → β → m (ForInStep β)) (step : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs x f = forIn xs x g := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [step a (by simp)]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b => exact ih b (fun z hz => step z (by simp [hz]))

theorem tables_callbacks (hdr : ByteArray) (size : Nat)
    (p q s t : Format → Nat → Slot → Nat)
    (hp : ∀ f, identify hdr = .ok f → ∀ i, i < f.field hdr f.header 0 .phnum →
      ∀ slot, slot ≠ .memorySize →
      p f (f.field hdr f.header 0 .phoff + i * f.field hdr f.header 0 .phentsize) slot =
      q f (f.field hdr f.header 0 .phoff + i * f.field hdr f.header 0 .phentsize) slot)
    (hs : ∀ f, identify hdr = .ok f → ∀ i, i < f.field hdr f.header 0 .shnum →
      s f (f.field hdr f.header 0 .shoff + i * f.field hdr f.header 0 .shentsize) =
      t f (f.field hdr f.header 0 .shoff + i * f.field hdr f.header 0 .shentsize)) :
    viewTables hdr size p s = viewTables hdr size q t := by
  cases hid : identify hdr with
  | error e => simp [viewTables, hid, Except.bind, bind, pure, Except.pure]
  | ok f =>
    simp [viewTables, hid, Except.bind, bind, pure, Except.pure]
    split <;> try simp_all [Except.bind, bind, pure, Except.pure]
    split <;> try simp_all [Except.bind, bind, pure, Except.pure]
    split <;> try simp_all [Except.bind, bind, pure, Except.pure]
    congr 1
    · apply loop_congr
      intro i hi acc
      have hi : i < f.field hdr f.header 0 .phnum := by simpa using hi
      have hm := hp i hi
      simp_all
    · funext v
      congr 1
      apply loop_congr
      intro i hi acc
      have hi : i < f.field hdr f.header 0 .shnum := by simpa using hi
      have hm := hs i hi
      simp_all
theorem extract_at (b : ByteArray) (start stop i : Nat) (h : i < stop-start) :
    (b.extract start stop)[i]? = b[start+i]? := by
  by_cases hi : start+i < b.size
  · have he : i < (b.extract start stop).size := by simp only [ByteArray.size_extract]; omega
    simp only [ByteArray.size_extract] at he
    simp [getElem?_def, hi, he, ByteArray.getElem_extract]
  · have he : ¬i < (b.extract start stop).size := by simp only [ByteArray.size_extract]; omega
    simp only [ByteArray.size_extract] at he
    simp [getElem?_def, hi, he]

theorem identify_prefix (bs : ByteArray) :
    identify (bs.extract 0 16) = identify bs := by
  simp [identify, ByteArray.extract_extract, extract_at bs 0 16 4 (by decide),
    extract_at bs 0 16 5 (by decide), extract_at bs 0 16 6 (by decide)]

theorem tables_header_congr (a b : ByteArray) (size : Nat)
    (p s : Format → Nat → Slot → Nat)
    (hi : identify a = identify b) (hz : a.size = b.size)
    (hf : ∀ (f : Format) (slot : Slot), f.field a f.header 0 slot = f.field b f.header 0 slot) :
    viewTables a size p s = viewTables b size p s := by
  simp only [viewTables, hi, hz, hf]
theorem read_licensed (src : ByteArray) (ws : StoredNeeded.Words) (reads : List Span)
    (h : StoredNeeded.Licensed src ws reads) (s : Span) (hs : s ∈ reads) :
    (f : Format) → f.read (StoredNeeded.emit src ws) s.pos s.len = f.read src s.pos s.len := by
  intro f
  apply read_congr
  intro j hj
  have eq := congrArg (fun b : ByteArray => b[j]?) (StoredNeeded.emit_read h hs)
  change ((StoredNeeded.emit src ws).extract s.pos (s.pos+s.len))[j]? =
    (src.extract s.pos (s.pos+s.len))[j]? at eq
  rw [extract_at _ s.pos (s.pos+s.len) j (by omega),
    extract_at _ s.pos (s.pos+s.len) j (by omega)] at eq
  exact eq

theorem view_emit_of_licensed (src : ByteArray) (ws : StoredNeeded.Words) (reads : List Span)
    (h : StoredNeeded.Licensed src ws reads)
    (hid : (⟨0,16⟩ : Span) ∈ reads)
    (hh : ∀ (f : Format) (slot : Slot), f.header.locate slot 0 ∈ reads)
    (hp : ∀ f, identify src = .ok f → ∀ i, i < f.field src f.header 0 .phnum →
      ∀ slot, slot ≠ .memorySize →
        f.program.locate slot (f.field src f.header 0 .phoff + i*f.field src f.header 0 .phentsize) ∈ reads)
    (hs : ∀ f, identify src = .ok f → ∀ i, i < f.field src f.header 0 .shnum →
      ∀ slot, f.sectionTable.locate slot
        (f.field src f.header 0 .shoff + i*f.field src f.header 0 .shentsize) ∈ reads) :
    view (StoredNeeded.emit src ws) = view src := by
  have ident : identify (StoredNeeded.emit src ws) = identify src := by
    rw [← identify_prefix (StoredNeeded.emit src ws), ← identify_prefix src]
    exact congrArg identify (StoredNeeded.emit_read h hid)
  have header : ∀ (f : Format) (slot : Slot),
      f.field (StoredNeeded.emit src ws) f.header 0 slot = f.field src f.header 0 slot := by
    intro f slot
    exact read_licensed src ws reads h _ (hh f slot) f
  unfold view
  rw [StoredNeeded.emit_size]
  rw [tables_header_congr _ src _ _ _ ident (StoredNeeded.emit_size) header]
  apply tables_callbacks
  · intro f hf i hi slot hslot
    exact read_licensed src ws reads h _ (hp f hf i hi slot hslot) f
  · intro f hf i hi
    funext slot
    exact read_licensed src ws reads h _ (hs f hf i hi slot) f
def formats : List Format := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
def slots : List Slot := [.ident,.kind,.machine,.version,.entry,.phoff,.shoff,.flags,
  .ehsize,.phentsize,.phnum,.shentsize,.shnum,.shstrndx,.offset,.address,
  .physicalAddress,.fileSize,.memorySize,.alignment,.name,.link,.info,.entrySize,.tag,.value]
def programSlots : List Slot := [.ident,.kind,.machine,.version,.entry,.phoff,.shoff,.flags,
  .ehsize,.phentsize,.phnum,.shentsize,.shnum,.shstrndx,.offset,.address,
  .physicalAddress,.fileSize,.alignment,.name,.link,.info,.entrySize,.tag,.value]
private theorem format_mem (f : Format) : f ∈ formats := by
  rcases f with ⟨w,m⟩; cases w <;> cases m <;> simp [formats]
private theorem slot_mem (s : Slot) : s ∈ slots := by cases s <;> simp [slots]
private theorem program_mem (s : Slot) (h : s ≠ .memorySize) : s ∈ programSlots := by
  cases s <;> simp_all [programSlots]

/-- Finite source read support. It excludes only the program memory-size field. -/
def footprint (src : ByteArray) (f : Format) : List Span :=
  [⟨0,16⟩] ++
  formats.flatMap (fun g => slots.map (g.header.locate · 0)) ++
  (List.range (f.field src f.header 0 .phnum)).flatMap (fun i => programSlots.map
    (f.program.locate · (f.field src f.header 0 .phoff+i*f.field src f.header 0 .phentsize))) ++
  (List.range (f.field src f.header 0 .shnum)).flatMap (fun i => slots.map
    (f.sectionTable.locate · (f.field src f.header 0 .shoff+i*f.field src f.header 0 .shentsize)))

theorem view_emit_footprint (src : ByteArray) (ws : StoredNeeded.Words) (f : Format)
    (hf : identify src = .ok f)
    (h : StoredNeeded.Licensed src ws (footprint src f)) :
    view (StoredNeeded.emit src ws) = view src := by
  apply view_emit_of_licensed src ws (footprint src f) h
  · simp [footprint]
  · intro g slot
    simp only [footprint, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨g,format_mem g,slot,slot_mem slot,rfl⟩))
  · intro g hg i hi slot hn
    have eq : g = f := Except.ok.inj (hg.symm.trans hf)
    subst g
    simp only [footprint, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨i,List.mem_range.mpr hi,slot,program_mem slot hn,rfl⟩)
  · intro g hg i hi slot
    have eq : g = f := Except.ok.inj (hg.symm.trans hf)
    subst g
    simp only [footprint, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨i,List.mem_range.mpr hi,slot,slot_mem slot,rfl⟩
end Patchelf.Elf.ClassView.DormantFrame

#print axioms Patchelf.Elf.ClassView.DormantFrame.view_emit_footprint
