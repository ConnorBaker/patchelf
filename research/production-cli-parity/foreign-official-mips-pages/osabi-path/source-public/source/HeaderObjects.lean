import HeaderResource
import VirtualRole
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck
private def marked (x : Except String α) : Except String {a // x=.ok a} :=
 match x with
 | .ok a => .ok ⟨a,rfl⟩
 | .error e => .error e

/-- Only original metadata, original object payloads, and the permitted header byte are enrolled. -/
def objects (c : Resource src code) : Except String (PLift
    (∃ vals, mipsPathObjects src=.ok vals ∧ mipsPathObjects (src.set! 7 code)=.ok vals)) := do
 let v := c.v
 let ⟨os,before⟩ ← marked (objectLocations v src)
 let same ← locations c
 let ⟨worlds,readWorlds⟩ ← marked (phtWorlds v (fun i=>v.format.field src v.format.program (v.phBase i)) .both)
 let proof := fun i : Fin worlds.length => (objectFrame src code v worlds[i].2.1 os c.fit).toOption
 if good : ∀ i, (proof i).isSome then
  let ⟨vals,read⟩ ← marked (mipsPathObjects src)
  have worldsSame := ModeVirtual.worlds_same src (words code) v (by
    intro i hi
    simpa only [emit_header src code c.fit] using c.program_fields i hi) .both
  have worldsNew := by simpa only [emit_header src code c.fit] using worldsSame
  have before' : objectLocations c.v src=.ok os := before
  have readWorlds' : phtWorlds c.v (fun i=>c.v.format.field src c.v.format.program (c.v.phBase i)) .both=.ok worlds := readWorlds
  return ⟨⟨vals,read,by
    rw [←read]
    unfold mipsPathObjects View.worldValues
    simp only [c.fresh,c.seen,bind,Except.bind,same.down,before',worldsNew,readWorlds']
    apply ModeObjects.mapM_eq
    intro w hw
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
    have frame := ((proof i).get (good i)).down
    change worlds[i]=w at hi
    rw [hi] at frame
    change objectValues c.v (src.set! 7 code) w.2.1 os=objectValues c.v src w.2.1 os at frame
    rw [frame]⟩⟩
 throw "OSABI changes an original file or mapped object payload"
end OsAbiCheck
#print axioms OsAbiCheck.objects
