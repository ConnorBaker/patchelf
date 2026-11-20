import PublicationChoice
import Swap
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement Patchelf.CLI
open Patchelf.Elf.ClassView.NeededRoleRows Patchelf.Research.NeededPublic
namespace VersionWord.Joint

def alternate (src : ByteArray) := replacementAlternative
  (args "libchoice.so".toUTF8 "other.so".toUTF8 "other.so".toUTF8 "libchoice.so".toUTF8 "published.elf") src

def PublicEffect (src : ByteArray) := ∃ (before after : MappedRequirements.Source) (original : Observation)
    (raw out : ByteArray), MappedRequirements.elect src = .ok (some before) ∧ interpret src = .ok original ∧
    foreignReplaceWithSpelling src swap 4096 = .ok raw ∧ cachePublication src raw (alternate src) = .ok out ∧
    MappedRequirements.elect out = .ok (some after) ∧
    (MappedRequirements.applyRename swap (before.meaning []) == after.meaning []) = true ∧
    interpret out = .ok (original.1.map (action swap),original.2) ∧ retainForeignOperands src out = .ok () ∧
    (∃ ss, (noRuntimeCache out.size).run out = .ok ((),ss)) ∧
    ∀ w, Reached src w →
      _root_.main ["--replace-needed","libchoice.so","other.so","--replace-needed","other.so",
        "libchoice.so","--output","published.elf","input.elf"] w = command "published.elf" out w

def qualifyPublication (src : ByteArray) : Except String (PLift (PublicEffect src)) := do
  let r ← sufficient src swap
  let ⟨valid⟩ ← needProof (Licensed src r.fitted.words r.spans ∧
    (src[4]? == some 1 || src[5]? == some 2) = true) "unsupported input class or cache footprint"
  let ⟨sp⟩ ← spelling
  return ⟨by
    let f := r.fitted
    let alt := emit src f.words
    have safe : (noRuntimeCache alt.size).run alt = .ok ((),r.spans) := by
      simpa only [alt,emit_size] using (noRuntimeCache src.size).replay (dst := alt) r.cache
        (fun _ k => emit_read valid.1 k)
    have alternative : alternate src () = .ok alt := by
      change (do let some source ← MappedRequirements.elect src | throw "no elected replacement"
                 replaceStoredOccurrences src swap source (← interpret src)) = _
      simp [r.owner.elected,r.seen,f.run,alt,Bind.bind,Except.bind]
    obtain ⟨names,aux,old,new⟩ := f.linked
    have obs := r.seen
    rw [old] at obs
    have accepts : Accepts src alt r.owner.source swap (r.original.1.map (action swap),r.original.2) := by
      rw [← Except.ok.inj obs]
      exact ⟨f.observed.check,new,f.operands⟩
    obtain ⟨raw,run,prior⟩ := r.feasible 4096
    have win : ∃ out, cachePublication src raw (alternate src) = .ok out ∧
        Accepts src out r.owner.source swap (r.original.1.map (action swap),r.original.2) := by
      obtain first | second := select_cache (raw:=raw) (alternate src) r.cache safe alternative
      · exact ⟨raw,first,prior⟩
      · exact ⟨alt,second,accepts⟩
    obtain ⟨out,chosen,checked,linked,keep⟩ := win
    obtain ⟨after,reading,same⟩ := agrees_of_check checked
    rw [MappedRequirements.source_action] at same
    exact ⟨r.owner.source,after,r.original,raw,out,r.owner.elected,r.seen,run,chosen,reading,same,linked,keep,selected_cache valid.2 r.cache chosen,
      fun w reached => literal_swap_output sp _ _ _ w reached valid.2 run chosen keep⟩⟩

theorem selected_public (h : (qualifyPublication src).isOk) : PublicEffect src := by
  cases r : qualifyPublication src with
  | ok p => exact p.down
  | error _ => simp [r,Except.isOk,Except.toBool] at h
end VersionWord.Joint
#print axioms VersionWord.Joint.selected_public
