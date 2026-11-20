import RoleWalk
import ObjectSource
import SelectedCollect
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
open Patchelf.Elf.ClassView.RuntimePathStop Patchelf.Research.Soname
namespace CountedStored.Objects

abbrev keyWorlds (s : PathNameSource) :=
  s.worlds.map fun w => (w.1,w.2.map key)

def collapse (ws : List (Nat × List Key)) : List (Nat × List (List ObjectValue × List ObjectValue)) :=
  ws.map fun w => (w.1,w.2.map fun _ => ([],[]))

theorem collapse_source (s : PathNameSource) : collapse (keyWorlds s) = emptyWorlds s := by
  simp [collapse,keyWorlds,emptyWorlds,List.map_map,Function.comp_def]

theorem memberKey {w : Nat × List PathNameRole} (hw : w ∈ s.worlds) (hr : r ∈ w.2) :
    key r ∈ (keyWorlds s).flatMap Prod.snd := by
  apply List.mem_flatMap.mpr
  exact ⟨_,List.mem_map_of_mem hw,List.mem_map_of_mem hr⟩

def qualify (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String (PLift (∀ t : PathNameSource,
      pathNameSource src = .ok (some s) → pathNameSource (emit src ws) = .ok (some t) →
      s.view=t.view → keyWorlds s = keyWorlds t →
      ∃ result, initialObjects src = .ok result ∧ initialObjects (emit src ws) = .ok result)) := do
  let ⟨secs⟩ ← collect (linkedPair s.view src ws) s.view.sections.zipIdx.toList
  let ⟨ms⟩ ← collect (mappedPair s.view src ws) ((keyWorlds s).flatMap Prod.snd)
  return ⟨fun t old fresh views keys => by
    refine ⟨_,observed s old (fun x hx => (secs x hx).1.1) (fun x hx => (secs x hx).1.2)
      (fun _ hw _ hr => (ms _ (memberKey hw hr)).1),?_⟩
    rw [←collapse_source s,keys,collapse_source]
    apply observed t fresh
    · rw [←views]; exact fun x hx => (secs x hx).2.1
    · rw [←views]; exact fun x hx => (secs x hx).2.2
    · intro w hw r hr
      rw [←views]
      apply (ms _ ?_).2
      rw [keys]; exact memberKey hw hr⟩

#print axioms qualify
end CountedStored.Objects

namespace CountedStored.Objects
open NameWalk
abbrev attach (f : Rs → PathStrings → α) (rows : Rs) (refs : PathStrings) :=
  (dynamicValue rows 6 "ambiguous object symbols" "missing object symbols",f rows refs)

deriving instance DecidableEq for Except

theorem project {α : Type} {a b : PathNameSource} {left right : Rs → PathStrings → α}
    (links : RoleWalk.linkView (attach left) a.linked = RoleWalk.linkView (attach right) b.linked)
    (worlds : RoleWalk.worldResources (attach left) a.worlds = RoleWalk.worldResources (attach right) b.worlds) :
    RoleWalk.linkView left a.linked = RoleWalk.linkView right b.linked ∧
    RoleWalk.worldView left a.worlds = RoleWalk.worldView right b.worlds ∧
    keyWorlds a = keyWorlds b := by
  have worldMap {β : Type} (f : List LoadPages × DeclaredSymbolNames × Except String Nat × α → β) :=
    congrArg (List.map fun (w : Nat × List _) => (w.1,w.2.map f)) worlds
  refine ⟨?_,?_,?_⟩
  · simpa only [RoleWalk.linkView,Array.map_map,Function.comp_def] using congrArg (Array.map Prod.snd) links
  · simpa [RoleWalk.worldResources,RoleWalk.runtimeResources,RoleWalk.worldView,RoleWalk.runtimeView,List.map_map,Function.comp_def] using
      worldMap (fun k => (k.2.1,k.2.2.2))
  · simpa [keyWorlds,RoleWalk.worldResources,RoleWalk.runtimeResources,key,coords,count,attach,List.map_map,Function.comp_def] using
      worldMap (fun k => (k.1,k.2.2.1,k.2.1.foldl (fun n ns => max n ns.size) 0))
#print axioms project
end CountedStored.Objects
