import LinkedNames
import RetainSource
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded
namespace ModeCommand
private instance : ReflBEq ByteArray where
  rfl := by intro a; cases a with | mk arr => exact beq_self_eq_true arr

def single (text : ByteArray) (rows : Array (Nat×ByteArray)) :=
  (rows.filter (fun r => pathTag r.1)).map Prod.snd == #[text]

/-- Actual independent linked and mapped reads, with the publication request
and retained row ordering compared by the selected executable observer. -/
def Observations (src out text : ByteArray) (tag : Nat) : Prop :=
 ∃ v w before after old fresh,
  view src=.ok v ∧ view out=.ok w ∧
  v.dynamicStrings src=.ok before ∧ w.dynamicStrings out=.ok after ∧
  v.mipsRoles src false=.ok old ∧ w.mipsRoles out false=.ok fresh ∧
  (single text before && old.all (fun (_,rs) => rs.all (fun (_,rows) => single text rows)))=true ∧
  (after == setPathRefs tag none before && fresh == ModeVirtual.modeValues tag old)=true

/-- Only original linked/mapped spellings are checked; both future reads follow
from the elected table/role transport certificates. -/
def publishedRoles (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s)
    (mode : tag=15 ∨ tag=29) :
    Except String (PLift (CLI.mipsModePublication src (emit src s.ws) text tag=.ok () ∧
      Observations src (emit src s.ws) text tag)) := do
  let ⟨before,original,fresh⟩ ← ModeVersions.linkedNames s mode
  let ⟨old,read⟩ ← ModeVersions.readOriginal (s.v.mipsRoles src false)
  let ⟨one⟩ ← ModeVersions.needProof
    (((single text before && (old.all (fun (_,rs) => rs.all (fun (_,rows) => single text rows)))) : Bool)=true)
    "expected one original MIPS path spelling"
  have mapped : s.v.mipsRoles (emit src s.ws) false=.ok (ModeVirtual.modeValues tag old) := by
    have h := ModeVirtual.roles_forward s cap mode
    rw [read] at h
    exact h
  have same : (ModeVirtual.modeValues tag old == old.map (fun (page,rs) =>
      (page,rs.map (fun (debug,rows) => (debug,setPathRefs tag none rows)))))=true :=
    beq_self_eq_true _
  return ⟨by
   refine ⟨?_,s.v,s.v,before,_,old,_,s.seen,cap.freshView,original,fresh,read,mapped,one,?_⟩
   ·
    simp only [CLI.mipsModePublication,s.seen,cap.freshView,original,fresh,read,mapped,
      bind,Except.bind]
    dsimp only [single] at one
    rw [one]
    simp [need,same]
    rfl
   · simp⟩
end ModeCommand
#print axioms ModeCommand.publishedRoles
