import PublicStored
import VersionEffects
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView StoredNeeded MappedPathSet Patchelf.Research.Soname Patchelf.CLI
namespace VersionSupport
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
private theorem outerCheck (s : PathNameSource) (src text out : ByteArray) (force : Bool)
    (single : PathOccurrences.multiple s = false) (plain : text.data.contains 0 = false)
    (vis : InterpSection.visible text = text) (ch : MappedPathSet.check src s text force out = .ok out) :
    PathOccurrences.check src s text force out = .ok out := by
  obtain ⟨_,target,read,_,_⟩ := check_sound ch
  have present : hasRequestRole s text = true := by
    cases present : hasRequestRole s text with
    | true => rfl
    | false => simp [MappedPathSet.check,present,need,bind,Except.bind] at ch
  simp only [MappedPathSet.check,present,need,ite_true,read,bind,Except.bind,pure,Except.pure] at ch
  simp only [PathOccurrences.check,read,single,vis,plain,ch,PathOccurrences.checkCounted,bind,Except.bind,pure,Except.pure,Bool.not_false,ite_true]

def publicPlace (src text : ByteArray) (force : Bool) :
    Except String {s : PathNameSource // pathNameSource src = .ok (some s) ∧
      ∀ page write, ∃ out, (do
        let res ← PathOccurrences.evidence src text force
        let out ← res.place src text force page write
        PathOccurrences.check src s text force out) = .ok out ∧ src ≠ out ∧
        Reopens s text force out ∧ VersionReads src out s} := do
  let ⟨s,read,choose⟩ ← publicStored src text force
  let ⟨single⟩ ← demand (PathOccurrences.multiple s = false) "requires at most one path per role"
  let ⟨plain⟩ ← demand (text.data.contains 0 = false) "requires ordinary pathname"
  let ⟨vis⟩ ← demand (InterpSection.visible text = text) "requires full visible request"
  let bad := fun (r : PathNameRole) => r.strings.any fun (tag,spelling) => pathTag tag && spelling.isNone
  let ⟨valid⟩ ← demand (s.worlds.any (fun (_,rs) => rs.any bad) = false) "requires readable original path roles"
  return ⟨s,read,fun page write => by
    obtain ⟨out,result,changed,effect,checked⟩ := choose (write page) (some (PathOccurrences.repairVersion src s text force))
    have chosen : PathOccurrences.choose src (some s) text force (write page) = .ok out := by
      simp only [PathOccurrences.choose,single,plain,Bool.not_false,Bool.false_eq_true,if_false,if_true,pure,Except.pure,bind,Except.bind,result]
    have elected : PathOccurrences.evidence src text force = .ok (.registered (some s)) := by
      unfold PathOccurrences.evidence
      simp only [read,Option.any]
      change (if s.worlds.any (fun w => w.2.any bad) && _ then _ else _) = _
      rw [valid]
      rfl
    have placed : (PathOccurrences.Evidence.registered (some s)).place src text force page write = .ok out := by
      simp only [PathOccurrences.Evidence.place,PathOccurrences.Evidence.choose,chosen,pure,Except.pure]
    refine ⟨out,?_,changed,effect,versionReads_of_checked changed checked⟩
    simp only [elected,placed,bind,Except.bind]
    exact outerCheck s src text out force single plain vis checked⟩
end VersionSupport
#print axioms VersionSupport.publicPlace
