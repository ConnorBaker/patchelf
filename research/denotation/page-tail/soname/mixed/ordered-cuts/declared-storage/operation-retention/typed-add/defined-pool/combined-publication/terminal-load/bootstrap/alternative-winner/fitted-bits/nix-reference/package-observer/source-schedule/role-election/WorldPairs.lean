import Paired
import ActualMapped
open Patchelf Elf ClassView StoredNeeded MappedPathSet
namespace StoredDispatch

def roleValue (observe : PathStrings → PathRoleValue (Option ByteArray)) (r : PathNameRole) :=
  (StoredPreflight.roleKey r,r.symbols,observe r.strings)
def worldValue (observe : PathStrings → PathRoleValue (Option ByteArray)) (w : Nat × List PathNameRole) :=
  (w.1,w.2.map (roleValue observe))

def oneWorld (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View)
    (w : Nat × List (List LoadPages × Nat)) :
    E (Both (inWorld v v.format src w) (inWorld v v.format (emit src ws) w)
      (worldValue (StoredSections.requested raw)) (worldValue observePathRole)) := do
  let ⟨bs,as,hb,ha,observed⟩ ← pairedList w.2
    (fun (ls,o) => StoredMeaning.mappedRole v v.format src ls o)
    (fun (ls,o) => StoredMeaning.mappedRole v v.format (emit src ws) ls o)
    (roleValue (StoredSections.requested raw)) (roleValue observePathRole) fun (ls,o) => do
      let ⟨(b,a),orig,fresh,keys,syms,paths⟩ ← StoredMapped.actual src ws raw v ls o
      return ⟨b,a,orig,fresh,Prod.ext keys (Prod.ext syms paths)⟩
  return ⟨(w.1,bs),(w.1,as),by simp only [inWorld,appendM_nil,hb]; rfl,
    by simp only [inWorld,appendM_nil,ha]; rfl, Prod.ext rfl observed⟩

def fromWorlds (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View)
    (replay : elections v v.format (emit src ws)=elections v v.format src) :
    E (Both (readWorlds v v.format src) (readWorlds v v.format (emit src ws))
      (List.map (worldValue (StoredSections.requested raw))) (List.map (worldValue observePathRole))) := do
  if hd : v.segments.any (·.kind == 2) then
    let ⟨ws',hw⟩ ← marked (elections v v.format src)
    let ⟨a,b,old,fresh,rel⟩ ← pairedList ws' _ _ _ _ (oneWorld src ws raw v)
    return ⟨a,b,by simp only [readWorlds,hd,↓reduceIte,hw,bind,Except.bind,appendM_nil];exact old,
      by simp only [readWorlds,hd,↓reduceIte,replay,hw,bind,Except.bind,appendM_nil];exact fresh,rel⟩
  else return ⟨[],[],by simp [readWorlds,hd];rfl,by simp [readWorlds,hd];rfl,rfl⟩
end StoredDispatch
