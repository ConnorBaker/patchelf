import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace Fields.Columns
abbrev Values := Slot → Nat
def segment (f : Format) (base : Nat) (p : Values) : Segment :=
  let flags := f.program.locate .flags base
  ⟨p .kind,⟨p .offset,p .fileSize⟩,p .flags,flags.pos+f.digit flags.len 0⟩
def sectionRow (s : Values) : ClassView.Section := ⟨s .name,s .kind,⟨s .offset,s .fileSize⟩,s .address,s .link⟩
def tabulate (n : Nat) (row : Nat → α) := ((List.range n).map row).toArray
def metadata (f : Format) (h : Values) (prog sec : Nat → Values) : View :=
  ⟨f,h .kind,h .shstrndx,⟨0,f.header.size⟩,⟨h .phoff,h .phnum*h .phentsize⟩,
   ⟨h .shoff,h .shnum*h .shentsize⟩,tabulate (h .shnum) (fun i => sectionRow (sec i)),
   tabulate (h .phnum) (fun i => segment f (h .phoff+i*h .phentsize) (prog i))⟩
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

structure HeaderFits (f : Format) (size : Nat) (h : Values) : Prop where
  sizeFit : f.header.size ≤ size
  kind : h .kind = 2 ∨ h .kind = 3
  ver : h .version = 1
  eh : h .ehsize = f.header.size
  ph : h .phentsize = f.program.size
  sh : h .shentsize = f.sectionTable.size
  names : h .shstrndx < h .shnum
  pht : h .phoff+h .phnum*h .phentsize ≤ size
  sht : h .shoff+h .shnum*h .shentsize ≤ size

def Names (tab : Array ClassView.Section) (idx : Nat) := ∀ i : Fin tab.size,
  tab[i].name = 0 ∨ tab[i].name < (if idx=0 then 0 else (tab[idx]?.map (·.file.len)).getD 0)
private theorem names_ok (tab : Array ClassView.Section) (idx : Nat) (h : Names tab idx) :
    checkNameOffsets tab idx (·.file.len) (·.name)=.ok () := by
  unfold checkNameOffsets
  have valid (i : Nat) (hi : i<tab.size) :
      (tab[i].name != 0 && (if idx == 0 then 0 else (tab[idx]?.map (·.file.len)).getD 0) ≤ tab[i].name)=false := by
    rcases h ⟨i,hi⟩ with z|lt
    · change tab[i].name=0 at z; simp [z]
    · simp; intro _; exact lt
  simp only [valid,Bool.false_eq_true,if_false]
  simp
  rfl

theorem view_columns (b : ByteArray) (f : Format) (h : Values) (prog sec : Nat→Values)
    (encoding : identify b=.ok f) (header : f.field b f.header 0=h)
    (fit : HeaderFits f b.size h)
    (ph : ∀ i<h .phnum, f.field b f.program (h .phoff+i*h .phentsize)=prog i)
    (sh : ∀ i<h .shnum, f.field b f.sectionTable (h .shoff+i*h .shentsize)=sec i)
    (inside : ∀ i<h .shnum, sec i .kind=8 ∨ sec i .offset+sec i .fileSize≤b.size)
    (names : Names (metadata f h prog sec).sections (h .shstrndx)) :
    view b=.ok (metadata f h prog sec) := by
  have kind : (h .kind==2 || h .kind==3)=true := by rcases fit.kind with z|z <;> simp [z]
  unfold view viewTables
  simp only [encoding,bind,Except.bind,pure,Except.pure]
  simp only [if_pos fit.sizeFit,header,kind,ite_true]
  simp only [if_pos fit.pht,if_pos fit.sht]
  simp only [fit.ph,fit.sh,beq_self_eq_true,if_pos fit.names,fit.ver,fit.eh,Bool.and_self,ite_true]
  have done {α β : Type} {a : α} {z : β} (act : Except String α) (next : α→Except String β)
      (g : act=.ok a) (k : next a=.ok z) : (act >>= next)=.ok z := by rw [g]; exact k
  apply done
  · apply rangeRows (row := fun i => segment f (h .phoff+i*h .phentsize) (prog i))
    intro i hi acc
    rw [←fit.ph,ph i hi]
    rfl
  · apply done
    · apply rangeRows (row := fun i => sectionRow (sec i))
      intro i hi acc
      rw [←fit.sh,sh i hi]
      rcases inside i hi with ht|hb
      · simp [ht,sectionRow]
      · simp [Span.within,hb,sectionRow]
    · have good := names_ok _ _ names
      dsimp only [metadata] at good
      rw [good]
      simp [metadata,fit.ph,fit.sh]
end Fields.Columns
#print axioms Fields.Columns.view_columns
