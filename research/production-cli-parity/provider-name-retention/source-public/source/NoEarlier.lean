import FitEquation
import EarlierStored
import Patchelf.Elf.NeededSpelling
import OriginalOwner
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement VersionWord.Joint ClassView.NeededRoleRows
namespace ProviderSource
set_option linter.unusedSimpArgs false
def declined (src old name : ByteArray) (s : Source) (el : elect src = .ok (some s)) (page : Nat) :
    Except String {e // foreignReplaceWithSpelling src [(old,name)] page = .error e} := do
  let ps := [(old,name)]
  let ⟨((),frame),absent⟩ ← record ((noRuntimeCache src.size).run src)
  let ⟨obs,obsRead⟩ ← record (interpret src)
  let ⟨(((f,sites),aux),reads),sr⟩ ← record ((requirements src.size).run src)
  match ass : assign src ps f sites with
  | .ok _ => throw "admitted nominal assignment"
  | .error e =>
    match fit : fittedSource src name false page (some old) with
    | .ok _ => throw "admitted fitted source"
    | .error why =>
      match occ : occurrencePlan src ps s with
      | .ok _ => throw "admitted original indices"
      | .error _ =>
        match mat : spellingMaterials src old name s with
        | .ok _ => throw "admitted original spelling"
        | .error _ =>
          let ⟨active⟩ ← needProof (effectivePairs ps s.dependencies = ps ∧
            effectivePairs ps (s.dependencies ++ obs.1.flatMap (fun v=>[v.2.1,v.2.2]) ++
              s.roles.flatMap (fun r=>r.requirements.map (·.provider))) = ps) "inactive source replacement"
          return ⟨why,by
            have markedEq {α : Type} {q : Except String α} {x : α} (h : q = .ok x) :
                marked q = .ok ⟨x,h⟩ := by cases h; rfl
            have nom : foreignStored src ps = .error e := by
              unfold foreignStored
              simp only [absent,bind,Except.bind,setFramed]
              rw [markedEq sr]
              simp [ass,bind,Except.bind]
            have placed := replaceSlot_stage src old name page
            obtain ⟨a,b⟩ := active
            change foreignReplaceWithSpelling src ps page = _
            simp only [foreignReplaceWithSpelling,foreignWith,el,nom,absent,obsRead,a,ps,
              placed,fit,replaceStoredOccurrences,occ,originalSpelling,b,mat,bind,Except.bind,Except.mapError,pure,Except.pure]⟩
end ProviderSource
