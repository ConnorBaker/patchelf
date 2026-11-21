import LinkedNames
import RetainSource
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded
namespace ModeCommand
private instance : ReflBEq ByteArray where
  rfl := by intro a; cases a with | mk arr => exact beq_self_eq_true arr

def single (text : ByteArray) (rows : Array (Nat×ByteArray)) :=
  (rows.filter (fun r => pathTag r.1)).map Prod.snd == #[text]

/-- Only original linked/mapped spellings are checked; both future reads follow
from the elected table/role transport certificates. -/
def publishedRoles (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s)
    (mode : tag=15 ∨ tag=29) :
    Except String (PLift (CLI.mipsModePublication src (emit src s.ws) text tag=.ok ())) := do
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
    simp only [CLI.mipsModePublication,s.seen,cap.freshView,original,fresh,read,mapped,
      bind,Except.bind]
    dsimp only [single] at one
    rw [one]
    simp [need,same]
    rfl⟩
end ModeCommand
#print axioms ModeCommand.publishedRoles
