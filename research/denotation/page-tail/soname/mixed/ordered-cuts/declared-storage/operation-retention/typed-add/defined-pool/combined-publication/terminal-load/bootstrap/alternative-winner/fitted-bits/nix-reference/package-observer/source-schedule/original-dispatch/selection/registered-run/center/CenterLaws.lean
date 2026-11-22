import Previous
import Run
open Patchelf Elf ClassView CLI
namespace SourceWindow

theorem read_valid (h : 31 ≤ va) : reading va mask b = Previous.reading va mask b := by
  simp only [reading, Previous.reading, windowStart, if_pos h]
  rfl
theorem proposal_same (src text key : ByteArray) (va mask) :
    proposal src text key va mask = Previous.proposal src text key va mask := by
  by_cases h : 31 ≤ va <;> simp only [proposal, Previous.proposal, windowStart, need, h, ↓reduceIte] <;> rfl
theorem choice_valid (h : 31 ≤ va) : windowChoice va mask key = Previous.windowChoice va mask key := by
  funext s r t spans
  simp only [windowChoice, Previous.windowChoice, windowStart, if_pos h]
  rfl
theorem observers_valid (h : 31 ≤ va) : observers va mask key = Previous.observers va mask key := by
  rw [observers, Previous.observers, show reading va mask = Previous.reading va mask from funext fun _ => read_valid h]
theorem read_low (h : ¬31 ≤ va) : reading va mask b = .error "source window extends below zero" := by
  simp only [reading,windowStart,if_neg h]
  rfl
theorem choice_low (h : ¬31 ≤ va) : windowChoice va mask key b r t spans = none := by
  simp only [windowChoice,windowStart,if_neg h]
  rfl
theorem context_low (h : ¬31 ≤ va) (registered : opts.consumers = observers va mask key ++ rest) :
    checkFileContext opts src out = .error "source window extends below zero" := by
  simp only [checkFileContext, registered, observers, FileConsumer.retain, List.cons_append, List.forM, read_low h]
  rfl
theorem admitted_low (offer : StoredAlternative) (h : ¬31 ≤ va) (registered : opts.consumers = observers va mask key ++ rest) :
    admittedStored? a opts src offer = none := by
  cases e : admittedStored? a opts src offer with
  | none => rfl
  | some result => exact nomatch (context_low h registered (out:=result.val.1)).symm.trans result.property
theorem command_valid (va : String) (h : 31 ≤ va.toNat!) (mode src dest text key mask : String) :
    main [mode,src,dest,text,key,va,mask] = Previous.command [mode,src,dest,text,key,va,mask] := by
  simp only [main, Previous.command, observers_valid h, choice_valid h]

theorem command_default (src dest text key va mask : String) :
    main ["default",src,dest,text,key,va,mask] = Previous.command ["default",src,dest,text,key,va,mask] := by
  rfl
end SourceWindow
#print axioms SourceWindow.admitted_low
