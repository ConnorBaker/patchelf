import Footprint
open Patchelf Elf FileTrailer
namespace Restored
private theorem memAdd (q : Interval) (a : Array Interval) (pos len : Nat) :
    q ∈ addRange a pos len ↔ q ∈ a ∨ (len≠0 ∧ q=⟨pos,pos+len⟩) := by
  by_cases n : len=0 <;> simp [addRange,n,Array.mem_push]

private theorem collect (xs : Array α) (f : α → Array Interval → Array Interval)
    (z : Interval) (p : α → Prop)
    (step : ∀ x a, z ∈ f x a ↔ z ∈ a ∨ p x) (a : Array Interval) :
    z ∈ Id.run (forIn xs a (fun x b => pure (.yield (f x b))) : Id (Array Interval)) ↔
      z ∈ a ∨ ∃ x ∈ xs, p x := by
  cases xs with
  | mk xs =>
    simp only [List.forIn_toArray]
    induction xs generalizing a with
    | nil => simp
    | cons x tail ih =>
      simp only [List.forIn_cons,pure_bind]
      rw [ih,step]
      simp [or_assoc]

private def addSection (x : SectionHeader) (a : Array Interval) :=
  if x.type != Layout.ShType.SHT_NULL && x.type != Layout.ShType.SHT_NOBITS then
    addRange a x.offset.val x.size.val else a
private def program (x : ProgramHeader) (a : Array Interval) :=
  if x.type != Layout.PhType.PT_NULL then addRange a x.offset.val x.filesz.val else a

theorem ranges (b : ByteArray) (e : ElfFile) (z : Interval) :
    let h:=e.header
    z ∈ (ownership b e).ranges ↔
      (h.ehsize.toNat≠0 ∧ z=⟨0,0+h.ehsize.toNat⟩) ∨
      (h.phnum.toNat*h.phentsize.toNat≠0 ∧ z=⟨h.phoff.val,h.phoff.val+h.phnum.toNat*h.phentsize.toNat⟩) ∨
      (h.shnum.toNat*h.shentsize.toNat≠0 ∧ z=⟨h.shoff.val,h.shoff.val+h.shnum.toNat*h.shentsize.toNat⟩) ∨
      (∃ x ∈ rows b h, x.type≠Layout.ShType.SHT_NULL ∧ x.type≠Layout.ShType.SHT_NOBITS ∧
        x.size.val≠0 ∧ z=⟨x.offset.val,x.offset.val+x.size.val⟩) ∨
      (∃ x ∈ e.phdrs, x.type≠Layout.PhType.PT_NULL ∧ x.filesz.val≠0 ∧ z=⟨x.offset.val,x.offset.val+x.filesz.val⟩) := by
  let h := e.header
  let starts := addRange (addRange (addRange #[] 0 h.ehsize.toNat) h.phoff.val (h.phnum.toNat*h.phentsize.toNat))
    h.shoff.val (h.shnum.toNat*h.shentsize.toNat)
  let secs := (forIn (rows b h) starts (fun x a => pure (.yield (addSection x a))) : Id (Array Interval))
  have s := collect (rows b h) addSection z
    (fun x => x.type≠Layout.ShType.SHT_NULL ∧ x.type≠Layout.ShType.SHT_NOBITS ∧ x.size.val≠0 ∧ z=⟨x.offset.val,x.offset.val+x.size.val⟩)
    (by intro x a; unfold addSection; split <;> simp_all [memAdd] <;> grind) starts
  have p := collect e.phdrs program z
    (fun x => x.type≠Layout.PhType.PT_NULL ∧ x.filesz.val≠0 ∧ z=⟨x.offset.val,x.offset.val+x.filesz.val⟩)
    (by intro x a; unfold program; split <;> simp_all [memAdd]) secs
  have eq : (ownership b e).ranges = Id.run (forIn e.phdrs secs (fun x a => pure (.yield (program x a))) : Id (Array Interval)) := by
    dsimp only [ownership,Id.run,bind,pure,secs,rows,starts,h]
    congr 1
    · congr 1
      funext x a
      unfold addSection
      split <;> rfl
    · funext x a
      unfold program
      split <;> rfl
  rw [eq]
  rw [p]
  change (z ∈ Id.run secs ∨ _) ↔ _
  change z ∈ Id.run secs ↔ _ at s
  rw [s]
  simp only [starts,memAdd,Array.not_mem_empty,false_or,h,or_assoc]
end Restored
