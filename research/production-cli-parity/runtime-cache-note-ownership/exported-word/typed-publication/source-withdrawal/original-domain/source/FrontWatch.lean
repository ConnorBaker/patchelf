import FrontResources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WithdrawInput
open CacheOmit
theorem Geometry.origins (g : Geometry src ws n) (qs : Apps.Request) :
    Apps.origins (emit src ws) qs = Apps.origins src qs := by
  obtain ⟨⟨fields⟩,_⟩ := numericOK g.rows g.widths
  have target : phtWorlds g.u (RowAt g.u (emit src ws) g.u.pht.pos) .both = .ok g.worlds := by
    rw [worldsGeometry g.layout.2.2 g.layout.2.1]
    unfold RowAt
    rw [g.layout.2.1,g.layout.1,NoteSelectors.worlds_eq _ _ _ _ fields,worlds_drop _ g.kind]
    exact g.sourceWorlds
  have localRead (ls : List LoadPages) (q : Span) :
      g.u.runtimeOrigin (some ls) (emit src ws) q.pos q.len = g.v.runtimeOrigin (some ls) src q.pos q.len := by
    cases hh : pageOrigin ls ⟨q.pos,q.len⟩ <;> simp [View.runtimeOrigin,hh,bind,Except.bind]
  have out := (ResolutionCache.Projection.view_eq g.big g.widths).trans g.haveTable
  unfold Apps.origins
  rw [out,g.haveView]
  simp only [bind,Except.bind]
  have t : phtWorlds g.u (fun i => g.u.format.field (emit src ws) g.u.format.program (g.u.phBase i)) .both = .ok g.worlds := target
  have s : phtWorlds g.v (fun i => g.v.format.field src g.v.format.program (g.v.phBase i)) .both = .ok g.worlds := g.sourceWorlds
  rw [t,s]
  simp only [localRead]

abbrev HeaderRead := omitPriv MappedWord headerSupport
theorem originalWatch (g : Geometry src ws n) (selected : writes src both=.ok ws)
    (original : Apps.origins src qs=.ok o) (header : Licensed src ws HeaderRead)
    (perm : Licensed src ws (o.flatMap Prod.snd)) :
    ∃ result, watch src both qs = .ok result ∧ result.1.words=ws ∧ result.1.areas=o := by
  let p : Prepared src both qs := ⟨ws,o,selected,original,fun _ mem => emit_read perm mem⟩
  have stageOK : stage src both qs=.ok p := by
    simp only [stage,markedOK selected,markedOK original,bind,Except.bind,dif_pos perm]
    rfl
  have pred := ((omitPriv MappedWord viewLaw) header).symm.trans
    ((ResolutionCache.Projection.view_eq g.big g.widths).trans g.haveTable)
  have elected := ((omitPriv MappedWord originLaw) header pred).symm.trans ((g.origins qs).trans original)
  simp only [watch,stageOK,bind,Except.bind,p,dif_pos header,markedOK pred,markedOK elected]
  exact ⟨_,rfl,rfl,rfl⟩
end Patchelf.Research.WithdrawInput
