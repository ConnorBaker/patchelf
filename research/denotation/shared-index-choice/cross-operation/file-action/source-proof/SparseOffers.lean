import SourceOffers
import ExactFramed
open Patchelf.Elf ClassView StoredNeeded NeededReplacement
namespace JointIndex

theorem offeredBytes (r : Request) {versions : VersionRequirements} (runtime : r.hasRuntime = true)
    (seen : interpret src = .ok (owners,versions))
    (wanted : r.wanted = (owners.map (action r.options),versions))
    (acquired : (requirements src.size).run src = .ok (((f,sites),aux),ss))
    (fields : Aligned (Offered src r.options f (frame ++ ss)) sites assignments)
    (lic : Licensed src (writes sites assignments) (frame ++ ss))
    (e : ElfFile) (page : Option Nat) :
    r.apply src e page false frame = .ok (emit src (writes sites assignments)) ∧
    interpret (emit src (writes sites assignments)) = .ok r.wanted := by
  obtain ⟨b,applied,obs,_⟩ := registeredOffers r runtime seen wanted acquired fields lic e page false
  have claim : Aligned (fun s a => Claimed src r.options f s a (frame ++ ss)) sites assignments := by
    clear acquired lic obs applied
    induction fields with
    | nil => exact .nil
    | cons h _ ih => exact .cons (offered_claim h) ih
  cases exactFramed r runtime acquired claim lic applied
  exact ⟨applied,obs⟩
end JointIndex
