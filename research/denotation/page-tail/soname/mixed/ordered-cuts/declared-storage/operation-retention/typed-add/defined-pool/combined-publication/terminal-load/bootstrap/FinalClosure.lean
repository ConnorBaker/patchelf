import Patchelf.CLI.Flags
import BootstrapPath
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace EnrolledBootstrap
attribute [local instance] byteArrayLawfulBEq
theorem absentSlots (rows : Array (Nat × Nat)) :
    (!rows.any (fun r => r.1 == 15 || r.1 == 29)) = true ↔ BootstrapPath.Allows rows := by
  rw [Array.any_eq']
  simp [BootstrapPath.Allows, lastTag?, Array.findRev?_eq_find?_reverse, Array.find?_eq_none]
  grind
theorem elected (h : bootstrapReading site b = .ok (support, rows)) :
    bootstrapPath site b = .ok support ↔ BootstrapPath.Allows rows := by
  rw [← absentSlots]
  cases hit : (!rows.any fun row => row.1 == 15 || row.1 == 29) <;>
    simp [bootstrapPath,h,ClassView.need,hit,bind,Except.bind,pure,Except.pure]
theorem retain [BEq α] [LawfulBEq α] (read : ByteArray → Except String α) :
    (FileConsumer.retain name read).check src out = .ok () ↔
    ∃ x, read src = .ok x ∧ read out = .ok x := by
  by_cases eq : src = out
  · subst out
    cases s : read src <;> simp [FileConsumer.retain,s,bind,Except.bind,pure,Except.pure]
  · cases s : read src with
    | error e => simp [FileConsumer.retain,s,bind,Except.bind]
    | ok a =>
      cases t : read out with
      | error e => simp [FileConsumer.retain,s,t,eq,bind,Except.bind]
      | ok b =>
        by_cases same : b = a
        · subst b; simp [FileConsumer.retain,s,t,bind,Except.bind,pure,Except.pure]
        · have ne : (b == a) = false := beq_eq_false_iff_ne.mpr same
          simp [FileConsumer.retain,s,t,eq,ne,bind,Except.bind,same,throw]
theorem all (cs : List FileConsumer) :
    (cs.forM fun c => c.check src out) = .ok () ↔ ∀ c ∈ cs, c.check src out = .ok () := by
  induction cs with
  | nil => simp; rfl
  | cons c cs ih =>
    cases e : c.check src out with
    | error e => simp [List.forM_cons, e, bind, Except.bind]
    | ok u => cases u; simp [List.forM_cons, e, bind, Except.bind]; exact ih
theorem noWrite (denied : checkFileContext opts src out = .error e) :
    commitPrepared a opts dest src (out,msg) = throw (IO.userError e) := by
  simp only [commitPrepared,denied,IO.ofExcept]; rfl
theorem permitted (allow : checkFileContext opts src out = .ok ()) :
    commitPrepared a opts dest src (out,msg) =
      commitPrepared a {opts with consumers := []} dest src (out,msg) := by
  simp only [commitPrepared]
  rw [allow]
  rfl
theorem identity (allowed : ∀ c ∈ opts.consumers, c.check src src = .ok ())
    (inPlace : a.value "--output" = none) :
    commitPrepared a opts dest src (src,none) = pure () := by
  rw [permitted ((all opts.consumers).mpr allowed)]
  simp [commitPrepared,checkFileContext,inPlace,IO.ofExcept]; rfl
theorem conflict (enrolled : site.consumer ∈ opts.consumers)
    (target : bootstrapReading site out = .ok (support,rows))
    (member : (tag,index) ∈ rows) (path : pathTag tag) :
    ∃ reason, commitPrepared a opts dest src (out,msg) = throw (IO.userError reason) := by
  have forbidden : ¬ BootstrapPath.Allows rows := fun h => BootstrapPath.noOccurrence h member path
  have test : (!rows.any (fun r => r.1 == 15 || r.1 == 29)) = false := by
    cases h : (!rows.any fun r => r.1 == 15 || r.1 == 29)
    · rfl
    · exact (forbidden ((absentSlots rows).mp h)).elim
  cases status : checkFileContext opts src out with
  | error e => exact ⟨e,noWrite status⟩
  | ok u =>
    cases u
    obtain ⟨x,_,h⟩ := (retain (bootstrapPath site)).mp ((all opts.consumers).mp status _ enrolled)
    simp [bootstrapPath,target,need,test,bind,Except.bind] at h
end EnrolledBootstrap
#print axioms EnrolledBootstrap.elected
#print axioms EnrolledBootstrap.retain
#print axioms EnrolledBootstrap.all
#print axioms EnrolledBootstrap.conflict
#print axioms EnrolledBootstrap.noWrite
#print axioms EnrolledBootstrap.permitted
#print axioms EnrolledBootstrap.identity
#print axioms EnrolledBootstrap.absentSlots
