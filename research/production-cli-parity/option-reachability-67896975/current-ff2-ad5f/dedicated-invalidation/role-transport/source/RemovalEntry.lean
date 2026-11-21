import Prefix
import Names
import Debug
import Entry
import CacheChain
open Patchelf Elf ClassView StoredNeeded I386Image
set_option smartUnfolding false
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
namespace CacheRemoval
abbrev Obs := Option (Nat×Nat) × Array Name
def act (names : List ByteArray) (x : Obs) : Obs := (x.1,keptDynamicStrings names false x.2)
def permission (p : Model) :=
  ((List.range p.v.segments.size).map p.ph).filterMap fun row =>
    if row .kind == 1 then some (row .flags &&& 2 != 0) else none
theorem writes (p : Model) (g : p.Frame) : ModeVirtual.writes p.v p.out=permission p := by
  unfold ModeVirtual.writes permission
  rw [List.map_congr_left (g:=p.ph) (fun i hi => p.program g i (List.mem_range.mp hi))]

def entryPair (v : View) (src : ByteArray) (ws : Words) (names : List ByteArray)
    (letModel : (model src ws v.format).Frame) (page : Nat) (ls : List LoadPages) (o : Nat) :
    Except String {val : Obs // ModeVirtual.entry v src page ls o=.ok val ∧
      ModeVirtual.entry (model src ws v.format).v (emit src ws) page ls o=.ok (act names val)} := do
  let p := model src ws v.format
  let g : p.Frame := letModel
  let ⟨⟨base,rows⟩,dynamic⟩ ← getRead (v.mappedDynamic src ls o)
  let ⟨⟨addr,pool⟩,poolRead⟩ ← getRead (v.mappedPool src ls rows)
  let ⟨names0,oldRefs⟩ ← getRead (refStrings pool rows)
  let q ← readPrefix p g ls o
  let ⟨geometry⟩ ← demand (q.base=base ∧ q.address=addr ∧ permission p=ModeVirtual.writes v src)
    "debugger or string coordinate changed"
  let ⟨bytes,_,target⟩ ← ModeObjects.protectedRead v src ws ls q.address q.length
  let ⟨original⟩ ← demand (bytes=pool) "original pool scope differs"
  have same : q.pool=pool := by
    have h := q.bytes
    rw [show p.out=emit src ws from fixed_out] at h
    change v.runtimeBytes (some ls) (emit src ws) q.address q.length=.ok q.pool at h
    exact (Except.ok.inj (h.symm.trans target)).trans original
  let ⟨keys⟩ ← demand (enrolled q.rows=(enrolled rows).filter (keepKey pool names)) "changed retained string indices"
  let ⟨dbg⟩ ← debug v.format base rows q.rows
  let ⟨value,old⟩ ← getRead (ModeVirtual.entry v src page ls o)
  have oldNon := ModeVirtual.nonempty dynamic
  have newNon := ModeVirtual.nonempty q.dynamic
  have newRefs := refs_removed pool names rows q.rows names0 oldRefs keys
  have eq : ModeVirtual.entry p.v p.out page ls o=act names <$> ModeVirtual.entry v src page ls o := by
    simp only [ModeVirtual.entry,oldNon,newNon,Bool.false_eq_true,if_false,pure_bind]
    have dynNew := q.dynamic
    unfold View.mappedDynamic at dynNew dynamic
    rw [dynNew,dynamic]
    simp only [bind,Except.bind]
    rw [q.poolRead,poolRead]
    simp only [bind,Except.bind]
    rw [same,newRefs,oldRefs,geometry.1]
    simp only [bind,Except.bind]
    change mipsDebugWord p.v.format base q.rows=mipsDebugWord v.format base rows at dbg
    rw [dbg,writes p g,geometry.2.2]
    have sz : p.out.size=src.size := fixed_out ▸ emit_size
    rw [sz]
    cases mipsDebugWord v.format base rows with
    | none => rfl
    | some val => rcases val with ⟨_,_⟩; dsimp only; simp only [show p.v.format=v.format from rfl]; split <;> rfl
  return ⟨value,old,by
    rw [←show p.out=emit src ws from fixed_out,eq,old]; rfl⟩
end CacheRemoval
