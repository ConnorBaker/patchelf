import StoredVersion
import SelectedSections
import SelectedRole
import CountsForRows
import RoleOutcome
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
open Patchelf.Research Soname PathPublication RuntimePathStop NameWalk
namespace VersionSupport
set_option synthInstance.maxSize 4096
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Effects := (Array (Nat × Option ByteArray) × Rs) × Rs × Rs × Rs
local instance : DecidableEq Effects := by unfold Effects NameWalk.Rs; infer_instance
def capture (f : Rs → PathStrings → PathStrings × Rs) (rows : Rs) (refs : PathStrings) : Effects :=
  (f rows refs,rows.filter (·.1 == 0x6ffffffe),rows.filter (·.1 == 6),rows.filter (fun w => !pathTag w.1))

abbrev KeyPlus := List LoadPages × DeclaredSymbolNames × ByteArray × Effects
def projectWorlds (fn : KeyPlus → β) (result : List (Nat × List KeyPlus)) :=
  result.map fun (page,rs) => (page,rs.map fn)
abbrev symbolKeys (s : PathNameSource) := s.worlds.map fun w =>
  (w.1,w.2.map fun (r : PathNameRole) => (r.layers,r.symbols,r.rows.filter (·.1 == 6),r.rows.filter (fun w => !pathTag w.1)))

def fresh (src text : ByteArray) (force : Bool) :
    Except String {rec : PathNameSource × Words × PathVersionNeeds.Meaning //
      let s := rec.1; let ws := rec.2.1; let meaning := rec.2.2
      pathNameSource src = .ok (some s) ∧ src ≠ emit src ws ∧
      MappedPathSet.stored src s (if force then 15 else 29) text = .ok (emit src ws) ∧
      ∃ t, pathNameSource (emit src ws) = .ok (some t) ∧ t.view = s.view ∧ symbolKeys t = symbolKeys s ∧
      normalize t.meaning = setMeaning s.meaning text force ∧ policies t = policies s ∧
      PathVersionNeeds.atSource src s = .ok meaning ∧ PathVersionNeeds.atSource (emit src ws) t = .ok meaning ∧
      PathVersionNeeds.check src s (emit src ws) t = .ok ()} := do
  let ⟨(s,ws,meaning),input,different,written,frame,views,old,_⟩ ← storedVersion src text force
  let ⟨v,hv⟩ ← marked (view src)
  let fixed ← fixedPair v src ws hv (views.trans hv)
  let some r := s.worlds.head? >>= (·.2.head?) | throw "missing elected role for count"
  let n := r.rows.size
  let L := capture (RoleOutcome.left text force)
  let R := capture RoleOutcome.right
  let ⟨sections⟩ ← qualifySectionsText L R n v src ws
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairWithPool id L R n v src ws (countsForRows v src ws) w.2.1 o) w.2.2) fixed.worlds
  return ⟨(s,ws,meaning),input,different,written,by
    obtain ⟨_,_,before,after,a,t,rfl,rfl,va,vt,syms,links,worlds⟩ :=
      RoleWalk.reads_with_pool id L R fixed.source fixed.output sections.toSectionsKeep sections.text roles
    obtain rfl := Option.some.inj (Except.ok.inj (before.symm.trans input))
    have ln := congrArg (Array.map Prod.fst) links
    have wn := congrArg (projectWorlds (fun x => (x.2.1,x.2.2.2.1))) worlds
    have kv := congrArg (projectWorlds (fun x => (x.1,x.2.2.2.2.1,x.2.2.1))) worlds
    have sk := congrArg (projectWorlds (fun x => (x.1,x.2.1,x.2.2.2.2.2))) worlds
    simp only [RoleWalk.linkView,Array.map_map,Function.comp_def,L,R,capture] at ln
    simp only [projectWorlds,RoleWalk.poolWorlds,RoleWalk.poolRoles,List.map_map,Function.comp_def,L,R,capture,id_eq] at wn kv sk
    have effects := RoleOutcome.effects syms ln wn
    have ver := reopened frame old (vt.trans va.symm) (show keys t = keys a from kv.symm)
    exact ⟨t,after,vt.trans va.symm,sk.symm,effects.1,effects.2,old,ver⟩⟩
end VersionSupport
#print axioms VersionSupport.fresh
