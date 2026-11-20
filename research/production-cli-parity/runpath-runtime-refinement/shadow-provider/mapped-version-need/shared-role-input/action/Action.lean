import Patchelf.Elf.NeededSpelling

open Patchelf.Elf
namespace Patchelf.Elf.VersionReference

@[simp] theorem request_id (r : Request) : Request.rename id r = r := rfl
@[simp] theorem request_comp (f g : ByteArray → ByteArray) (r : Request) :
    Request.rename g (Request.rename f r) = Request.rename (g ∘ f) r := rfl

@[simp] theorem binding_id (b : Binding) : Binding.rename id b = b := by
  cases b with
  | imported _ => rfl
  | exact n r => cases r <;> rfl

@[simp] theorem binding_comp (f g : ByteArray → ByteArray) (b : Binding) :
    Binding.rename g (Binding.rename f b) = Binding.rename (g ∘ f) b := by
  cases b with
  | imported _ => rfl
  | exact n r => cases r <;> rfl

end Patchelf.Elf.VersionReference

namespace Patchelf.Elf.MappedRequirements
@[simp] theorem tagged_id (r : Nat × ByteArray) : renameTagged id r = r := by simp [renameTagged]
@[simp] theorem tagged_comp (f g : ByteArray → ByteArray) (r : Nat × ByteArray) :
    renameTagged g (renameTagged f r) = renameTagged (g ∘ f) r := by
  by_cases h : r.1 == 1 <;> simp [renameTagged,h]

theorem observation_id (s : Observation) : s.rename id = s := by
  cases s
  simp [Observation.rename, List.map_id_fun, funext tagged_id,
    funext VersionReference.binding_id]

theorem observation_comp (s : Observation) (f g : ByteArray → ByteArray) :
    (s.rename f).rename g = s.rename (g ∘ f) := by
  cases s
  simp [Observation.rename, Function.comp_def, Prod.map, List.map_map, Option.map_map, Array.map_map]
end Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.VersionReference
open Patchelf.Elf.StoredNeeded

theorem slots_rename (reqs : List Requirement) (pairs : List Names) :
    slots reqs pairs = (slots reqs []).map (Prod.map id (Request.rename (StoredNeeded.rename pairs))) := by
  simp [slots,List.map_flatMap,Function.comp_def,Prod.map,Request.rename,StoredNeeded.rename]

theorem lookup_rename (xs : List (Nat × Request)) (n : Nat) (f : ByteArray → ByteArray) :
    (xs.map (Prod.map id (Request.rename f))).lookup n = (xs.lookup n).map (Request.rename f) := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    rcases x with ⟨i,r⟩
    by_cases e : n == i <;> simp [List.lookup, e, h]

theorem requested_rename (reqs : List Requirement) (pairs : List Names) (n : Nat) :
    request reqs pairs n = (request reqs [] n).map (Request.rename (StoredNeeded.rename pairs)) := by
  unfold request
  rw [slots_rename reqs pairs, ← List.map_reverse, lookup_rename]

theorem selected_rename (f : ClassView.Format) (symbols : ByteArray) (i raw : Nat) (allow : Bool)
    (g : ByteArray → ByteArray) (r : Option Request) :
    selectedBinding f symbols i raw allow (r.map (Request.rename g)) =
      Binding.rename g (selectedBinding f symbols i raw allow r) := by
  cases r with
  | none => rfl
  | some r =>
    by_cases h : ordinary f symbols i raw allow && r.hash != 0 <;>
      simp [selectedBinding,Binding.rename,Request.rename,h]

theorem bindings_rename (f : ClassView.Format) (reqs : List Requirement) (pairs : List Names)
    (allow : Bool) (t : MappedVersym.Table) :
    bindings f reqs pairs allow t = (bindings f reqs [] allow t).map (Binding.rename (StoredNeeded.rename pairs)) := by
  simp only [bindings,List.map_map]
  apply List.map_congr_left
  intro i _
  exact (congrArg (selectedBinding f t.symbols i (f.read t.indices (i*2) 2) allow)
    (requested_rename reqs pairs _)).trans (selected_rename ..)

end Patchelf.Elf.VersionReference

namespace Patchelf.Elf.MappedRequirements

theorem meaning_prior_fields (s : Source) (p : List StoredNeeded.Names) :
    s.meaning p = ⟨s.names.map (Array.map fun (tag,n) => (tag, if tag == 1 then StoredNeeded.rename p n else n)),
      meaning (s.roles.map (·.requirements)) p, MappedDefinitions.meaning (s.roles.map (·.definitions)),
      s.roles.map (·.symbols.exports), s.roles.map fun r => r.symbols.table?.map (VersionReference.bindings
        s.view.format (r.requirements.map fun e => (e.provider,e.requirement.2)) p (!(r.dynamic.2.any (·.1 == 0x6ffffffc))))⟩ := by
  simp [Source.meaning,Source.observe,Observation.rename,renameTagged,meaning,Prod.map,
    Function.comp_def,StoredNeeded.rename,List.map_map,Option.map_map]
  intro a _
  cases a.symbols.table? with
  | none => rfl
  | some t => exact congrArg some (VersionReference.bindings_rename _ _ p _ t).symm

end Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.MappedRequirements
deriving instance ReflBEq, LawfulBEq for ByteArray
deriving instance ReflBEq, LawfulBEq for ClassView.Span
deriving instance ReflBEq, LawfulBEq for MappedVersym.Lookup
deriving instance ReflBEq, LawfulBEq for VersionReference.Request
deriving instance ReflBEq, LawfulBEq for VersionReference.Binding
deriving instance ReflBEq, LawfulBEq for Observation

theorem check_iff (elected : elect dst = .ok (some target)) :
    checkElected (some source) dst pairs = .ok () ↔
      source.observe.rename (StoredNeeded.rename pairs) = target.observe := by
  simp [checkElected,elected,Source.meaning,ClassView.need,Bind.bind,Except.bind,pure,Except.pure]

theorem two_file_checks (middleRead : elect mid = .ok (some middle))
    (targetRead : elect dst = .ok (some target)) (first : checkElected (some source) mid p = .ok ())
    (second : checkElected (some middle) dst q = .ok ()) :
    source.observe.rename (StoredNeeded.rename q ∘ StoredNeeded.rename p) = target.observe := by
  rw [← observation_comp, (check_iff middleRead).mp first, (check_iff targetRead).mp second]

end Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.MappedRequirements
theorem check_reads (source : Source) (dst : ByteArray) (pairs : List StoredNeeded.Names) :
    checkElected (some source) dst pairs = .ok () ↔ ∃ target, elect dst = .ok (some target) ∧
      source.observe.rename (StoredNeeded.rename pairs) = target.observe := by
  cases he : elect dst with
  | error err => simp [checkElected,he,Bind.bind,Except.bind]
  | ok found =>
    cases found with
    | none => simp [checkElected,he,Bind.bind,Except.bind,throw]
    | some target => simp [check_iff he]

theorem composed_file_checks (sourceRead : elect src = .ok (some source))
    (first : NeededReplacement.checkForeignNames src mid p = .ok ())
    (second : NeededReplacement.checkForeignNames mid dst q = .ok ()) :
    ∃ target, elect dst = .ok (some target) ∧
      source.observe.rename (StoredNeeded.rename q ∘ StoredNeeded.rename p) = target.observe := by
  simp only [NeededReplacement.checkForeignNames,sourceRead,Bind.bind,Except.bind] at first
  obtain ⟨middle,hm,h₁⟩ := (check_reads ..).mp first
  simp only [NeededReplacement.checkForeignNames,hm,Bind.bind,Except.bind] at second
  obtain ⟨target,ht,h₂⟩ := (check_reads ..).mp second
  exact ⟨target,ht, by rw [← observation_comp,h₁,h₂]⟩
end Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.MappedRequirements
def Observation.fields (v : Observation) := (v.names,v.requirements,v.definitions,v.exports,v.bindings)
theorem compare_prior_product (a b : Observation) : (a == b) = (a.fields == b.fields) := by
  cases a; cases b; rfl
end Patchelf.Elf.MappedRequirements

namespace Patchelf.Elf.MappedRequirements
theorem retained_exports_definitions (s : Observation) (f : ByteArray → ByteArray) :
    (s.rename f).definitions = s.definitions ∧ (s.rename f).exports = s.exports := ⟨rfl,rfl⟩
theorem retained_non_needed (row : Nat × ByteArray) (h : row.1 ≠ 1) (f : ByteArray → ByteArray) :
    renameTagged f row = row := by simp [renameTagged,h]
end Patchelf.Elf.MappedRequirements

#print axioms Patchelf.Elf.MappedRequirements.meaning_prior_fields
#print axioms Patchelf.Elf.MappedRequirements.observation_id
#print axioms Patchelf.Elf.MappedRequirements.observation_comp
#print axioms Patchelf.Elf.MappedRequirements.composed_file_checks
#print axioms Patchelf.Elf.MappedRequirements.compare_prior_product
#print axioms Patchelf.Elf.MappedRequirements.retained_exports_definitions
#print axioms Patchelf.Elf.MappedRequirements.retained_non_needed

namespace Patchelf.Elf.MappedRequirements
theorem original_empty_check (hs : elect src = .ok (some source)) :
    NeededReplacement.checkForeignNames src src [] = .ok () := by
  simp only [NeededReplacement.checkForeignNames,hs,Bind.bind,Except.bind,check_iff hs]
  exact observation_id source.observe
end Patchelf.Elf.MappedRequirements
#print axioms Patchelf.Elf.MappedRequirements.original_empty_check
