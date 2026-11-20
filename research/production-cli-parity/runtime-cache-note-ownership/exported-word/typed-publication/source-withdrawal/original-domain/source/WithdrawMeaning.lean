import WithdrawGeometry
import NoteWithdrawRows
namespace Patchelf.Research.CacheOmit
open Elf Elf.ClassView Elf.StoredNeeded Elf.ResolutionCache
local instance : DecidableEq Format := fun ⟨w,m⟩ ⟨v,b⟩ => by simp only [Format.mk.injEq]; infer_instance
local instance : DecidableEq Span := fun ⟨p,n⟩ ⟨q,m⟩ => by simp only [Span.mk.injEq]; infer_instance
private abbrev World := Nat × List LoadPages × List Nat
private def atOrigin (v : View) (b : ByteArray) (layers : List LoadPages) (o : Nat) : Except String RetainedNotes := do
  need ((Span.mk o v.pht.len).within b.size) "elected runtime program table outside file"
  let areas ← noteAreasIn v b.size (RowAt v b o) [layers]
  return (← areas.mapM (·.meanings v.format b)).filter (!·.isEmpty)
private def atWorld (v : View) (b : ByteArray) (w : World) := do
  return (w.1,← w.2.2.mapM (atOrigin v b w.2.1))
private theorem read (hv : view b = .ok v)
    (hw : phtWorlds v (RowAt v b v.pht.pos) .both = .ok worlds) :
    roleNotes b = worlds.mapM (atWorld v b) := by
  unfold roleNotes visitNoteRoles
  rw [hv]
  change (do let w ← phtWorlds v (RowAt v b v.pht.pos) .both; w.mapM (atWorld v b)) = _
  rw [hw]; rfl
private def paired {f g : α → Except String β} (trans : β → β)
    (get : (a : α) → Except String {b // f a = .ok b ∧ g a = .ok (trans b)}) :
    (xs : List α) → Except String {bs // xs.mapM f = .ok bs ∧ xs.mapM g = .ok (bs.map trans)}
  | [] => pure ⟨[],rfl,rfl⟩
  | a::as => do
    let ⟨b,ho,hn⟩ ← get a
    let ⟨bs,obt,rec⟩ ← paired trans get as
    return ⟨b::bs,by rw [List.mapM_cons,ho,obt]; rfl,by rw [List.mapM_cons,hn,rec]; rfl⟩
private def singleOrigin (src : ByteArray) (ws : Words) (v u : View) (n : Nat)
    (fmt : u.format=v.format) (cnt : u.segments.size=v.segments.size) (tab : u.pht=v.pht)
    (valid : Licensed src ws []) (layers : List LoadPages) (o : Nat) :
    Except String {gs // atOrigin v src layers o = .ok gs ∧ atOrigin u (emit src ws) layers o=.ok (dropCache gs)} := do
  let old := RowAt v src o
  let ⟨_,fit⟩ ← marked (need ((Span.mk o v.pht.len).within src.size) "elected runtime program table outside file")
  if kind : old n .kind = 4 then
    let ⟨rows⟩ ← rowsMatch src ws v.format o v.segments.size (dropRow old n) valid
    let ⟨a,ha⟩ ← marked (noteAreasIn v src.size old [layers])
    let t ← qualifyGroups src ws v.format n a
    have whole : noteAreasIn u src.size (RowAt u (emit src ws) o) [layers] = .ok (a.filter (·.segment != n)) := by
      rw [areasGeometry cnt]
      change noteAreasIn v src.size (fun i => u.format.field _ u.format.program (o+i*u.format.program.size)) _ = _
      rw [fmt, NoteSelectors.areas_eq v _ _ _ _ rows]
      exact areas_drop v kind ha
    return ⟨t.before.filter (!·.isEmpty),by simp [atOrigin,fit,ha,t.original,Bind.bind,Except.bind,pure,Except.pure,old],
      by simp only [atOrigin,emit_size,tab,fit,Bind.bind,Except.bind,whole,fmt,t.retained,Pure.pure,Except.pure]
         exact congrArg Except.ok t.relation⟩
  throw "original selected program is not a NOTE"
def withdrawnGroups (src : ByteArray) (ws : Words) (n : Nat) :
    Except String {old // roleNotes src=.ok old ∧ roleNotes (emit src ws)=.ok (expectedRoles old)} := do
  let ⟨v,hv⟩ ← marked (view src)
  if ok : 64 ≤ src.size ∧ Licensed src ws [] then
    let ⟨u,hu⟩ ← marked (Projection.table src ws)
    if geo : u.format = v.format ∧ u.pht = v.pht ∧ u.segments.size = v.segments.size then
      have ⟨fmt,tab,cnt⟩ := geo
      let p := RowAt v src v.pht.pos
      if kind : p n .kind = 4 then
        let ⟨fields⟩ ← rowsMatch src ws v.format v.pht.pos v.segments.size (dropRow p n) ok.2
        let ⟨worlds,hw⟩ ← marked (phtWorlds v p .both)
        have target : phtWorlds u (RowAt u (emit src ws) u.pht.pos) .both = .ok worlds := by
          rw [worldsGeometry cnt tab]
          unfold RowAt; rw [tab,fmt,NoteSelectors.worlds_eq v _ _ _ fields,worlds_drop v kind]
          exact hw
        let tr := fun (w : Nat × List RetainedNotes) => (w.1,w.2.map dropCache)
        let ⟨old,hs,hr⟩ ← paired (f:=atWorld v src) (g:=atWorld u (emit src ws)) tr (fun w => do
          let ⟨groups,base,after⟩ ← paired dropCache (singleOrigin src ws v u n fmt cnt tab ok.2 w.2.1) w.2.2
          return ⟨(w.1,groups),by simp [atWorld,base,Bind.bind,Except.bind,pure,Except.pure],
            by simp [atWorld,after,tr,Bind.bind,Except.bind,pure,Except.pure]⟩) worlds
        return ⟨old,(read hv hw).trans hs,(read ((Projection.view_eq ok.1 ok.2).trans hu) target).trans hr⟩
      throw "original nominal program is not a NOTE"
    throw "header geometry differs"
  throw "invalid physical assignment"
def withdrawal (src : ByteArray) (ws : Words) :
    Except String {old // roleNotes src=.ok old ∧ roleNotes (emit src ws)=.ok (expectedRoles old)} := do
  let n ← CacheWord.note src
  withdrawnGroups src ws n.segment
end Patchelf.Research.CacheOmit
#print axioms Patchelf.Research.CacheOmit.withdrawal
