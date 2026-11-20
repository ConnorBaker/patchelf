import Patchelf.Elf.NeededReplacement

namespace Patchelf.Research.NeededPublic
open Elf StoredNeeded
open NeededReplacement (Request)

structure SourcePlan (src : ByteArray) (options : List Names) where
  format : ClassView.Format
  sites : List Site
  versions : VersionRequirements
  reads : List ClassView.Span
  shape : (requirements src.size).run src = .ok (((format,sites),versions),reads)
  assignments : {a // Aligned (Claimed src options format) sites a}
  chosen : assign src options format sites = .ok assignments
  licensed : Licensed src (writes sites assignments.val) reads

def SourcePlan.words (p : SourcePlan src options) := writes p.sites p.assignments.val
def SourcePlan.owners (p : SourcePlan src options) := p.assignments.val.map Prod.fst

def fromSource (src : ByteArray) (options : List Names) : Except String (SourcePlan src options) := do
  let ⟨(((f,sites),versions),reads),shape⟩ ← marked ((requirements src.size).run src)
  let ⟨assignments,chosen⟩ ← marked (assign src options f sites)
  if licensed : Licensed src (writes sites assignments.val) reads then
    return ⟨f,sites,versions,reads,shape,assignments,chosen,licensed⟩
  else throw "conflicting stored NEEDED words"

theorem SourcePlan.emits (p : SourcePlan src options) :
    ∃ r, set src options = .ok r ∧ r.val = emit src p.words := by
  have marked_ok {α : Type} {x : α} {res : Except String α} (h : res = .ok x) : marked res = .ok ⟨x,h⟩ := by cases h; rfl
  have mark : marked ((requirements src.size).run src) = .ok ⟨_, p.shape⟩ := marked_ok p.shape
  simp [StoredNeeded.set, StoredNeeded.setFramed, mark, p.chosen, p.licensed, Bind.bind, Except.bind, pure, Except.pure, words]

theorem SourcePlan.seen (p : SourcePlan src options) :
    interpret src = .ok (p.owners, p.versions) := by
  have h := decoded p.assignments.property (fun _ hw => emit_word p.licensed hw)
  simp [interpret,p.shape,h.1,owners,Bind.bind,Except.bind,pure,Except.pure]

/-- The production request selects the concrete original-source assignments. -/
theorem SourcePlan.replacement (p : SourcePlan src options) (e : ElfFile)
    (runtime : e.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true)
    (changed : (p.owners.map (action options) == p.owners) = false) (page : Option Nat) :
    ∃ r, NeededReplacement.request src e options = .ok (some r) ∧
      r.apply src e page = .ok (emit src p.words) ∧
      interpret (emit src p.words) = .ok (p.owners.map (action options),p.versions) := by
  obtain ⟨cert,run,wire⟩ := p.emits
  obtain ⟨old,aux,source,target⟩ := cert.property.2
  rw [p.seen] at source
  cases source
  rw [wire] at target
  generalize req : NeededReplacement.request src e options = res
  unfold NeededReplacement.request at req
  simp [runtime,p.seen,changed,Bind.bind,Except.bind,pure,Except.pure] at req
  subst res
  generalize p.owners.any _ = flag
  refine ⟨⟨options,true,_,flag⟩,rfl,?_,target⟩
  simp [Request.apply,run,wire,Request.check,target,Bind.bind,Except.bind,pure,Except.pure]

end Patchelf.Research.NeededPublic
