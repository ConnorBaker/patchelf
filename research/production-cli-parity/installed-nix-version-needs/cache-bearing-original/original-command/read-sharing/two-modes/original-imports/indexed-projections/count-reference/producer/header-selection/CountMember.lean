import Count
import LayoutTransfer
namespace Patchelf.Elf.ResolutionCache.Phases
open Reader Writer ClassView StoredNeeded

private theorem kept (w : Span × ByteArray) (x : Bounded src) (m : w ∈ x.val) (p b) :
    w ∈ (put src x p b).val := by
  unfold put push
  split
  · exact List.mem_cons_of_mem _ m
  · exact m

theorem count_member {e : ElfFile} {g : Geometry} (enough : 64 ≤ src.size)
    (run : assignments src e note g = .ok x) :
    (⟨60,2⟩,writeU16 (e.sections.size-1).toUInt16) ∈ x.val := by
  let w : Span × ByteArray := (⟨60,2⟩,writeU16 (e.sections.size-1).toUInt16)
  let H := {s : Bounded src // w ∈ s.val}
  let p : H → Nat → ByteArray → H := fun a o b => ⟨put src a.val o b,kept w _ a.property o b⟩
  let start := put src (put src (put src (empty src) g.off ⟨Array.replicate g.len 0⟩)
    56 (writeU16 g.phdrs.size.toUInt16)) 60 w.2
  have hs : w ∈ start.val := by
    change w ∈ (if 60+2 ≤ src.size then w::_ else _)
    simp [show 60+2 ≤ src.size by omega]
  let initial : H := if note < e.header.shstrndx.toNat then
    p ⟨start,hs⟩ 62 (writeU16 (e.header.shstrndx-1)) else ⟨start,hs⟩
  have prog := program_transfer (fun a : H => a.val) p (put src) (by intros; rfl) initial g.ph g.phdrs
  unfold assignments layout at run
  simp only [pure_bind] at run
  let rest := fun (a : Bounded src) => do
    let (s,allowed) ← sectionRows (put src) e src note g.sh a
    let z ← symbolRows (put src) (fun x => readByte src x.val) (get16 src) e note s
    unless allowed do throw "cache sh_info transport conflicts with an independently declared payload"
    pure z
  have hrun : (programRows (put src) g.ph g.phdrs initial.val >>= rest) = .ok x := by
    by_cases test : note < e.header.shstrndx.toNat <;>
      simpa only [initial,test,↓reduceIte,start,rest,p,w] using run
  clear run
  dsimp only [rest] at hrun
  rw [prog] at hrun
  cases hp : programRows p g.ph g.phdrs initial with
  | error _ => simp [hp,Except.map,bind,Except.bind] at hrun
  | ok a =>
    simp only [hp,Except.map,bind,Except.bind] at hrun
    rw [section_transfer (fun a : H => a.val) p (put src) (by intros; rfl)] at hrun
    cases hq : sectionRows p e src note g.sh a with
    | error _ => simp [hq,Except.map] at hrun
    | ok ab =>
      obtain ⟨b,ok⟩ := ab
      simp only [hq,Except.map] at hrun
      rw [symbol_transfer (fun a : H => a.val) p (put src) (by intros; rfl)
        (fun a => readByte src a.val.val) _ (by intros; rfl) (fun a => get16 src a.val) _
        (by intros; rfl)] at hrun
      cases hc : symbolRows p (fun a => readByte src a.val.val) (fun a => get16 src a.val) e note b with
      | error _ => simp [hc,Except.map] at hrun
      | ok c =>
        cases ok <;> simp_all [Except.map,pure,Except.pure]
        exact hrun ▸ c.property

/-- The source producer supplies the count word and its width through its normal
parsed-file validity. The table model and assignment run are fields of Ready. -/
theorem assigned_cache_sections (pe : ParsedElf) (enough : 64 ≤ src.size)
    (run : assignments src pe.elf note g = .ok x)
    (held : Licensed src x.val [⟨40,8⟩]) (model : Projection.table src x.val = .ok v)
    (fmt : v.format = le64) :
    view (emit src x.val) = .ok v ∧
    le64.field (emit src x.val) le64.header 0 .shentsize = 64 ∧
    v.sht = ⟨le64.field src le64.header 0 .shoff,(pe.elf.sections.size-1)*64⟩ := by
  have hn := pe.isValid.header_counts.2.1
  have limit := pe.elf.header.shnum.toNat_lt
  exact projected_cache_sections _ _ _ enough held model fmt (by omega) (count_member enough run)
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.assigned_cache_sections
