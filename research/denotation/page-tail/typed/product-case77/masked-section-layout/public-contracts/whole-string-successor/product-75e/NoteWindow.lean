import CleanInput
open Patchelf Elf ClassView MappedPathSet StoredNeeded I386Image PoolSource
namespace Moved.NoteWindow
/-- A note parser observes its extent, alignment, and relative bytes at each elected origin. -/
def roles (b : SourceReads.File) (v : View) : E RoleNotes := do
  let f := v.format
  let program := fun i => b.field f f.program (v.phBase i)
  (← phtWorlds v program .both).mapM fun (page,layers,origins) => do
    let groups ← origins.mapM fun origin => do
      let table : Span := ⟨origin,v.pht.len⟩
      need (table.within b.size) "elected runtime program table outside file"
      let row := fun i => b.field f f.program (origin+i*f.program.size)
      let areas ← noteAreasIn v b.size row [layers]
      let rows ← areas.mapM fun a => do
        let bytes := b.window a.area
        recordsIn f a bytes fun kind _ name desc => some (kind,name.bytes bytes,desc.bytes bytes)
      return rows.filter (!·.isEmpty)
    return (page,groups)

theorem actual (read : view data=.ok v) : roles (SourceReads.actual data) v = roleNotes data := by
  unfold roleNotes visitNoteRoles
  rw [read]
  rfl

def kept (r : Moved.Result src raw) (v : View) (seen : view r.clean=.ok v) :
    E (PLift (∃ original, roleNotes src=.ok original ∧ (NoteFrame.byUse original).check r.clean=.ok ())) := do
  let ⟨old,original⟩ ← getRead (roleNotes src)
  let ⟨fresh,predicted⟩ ← getRead (roles r.file v)
  let ⟨same⟩ ← demand ((fresh==old)=true) "assigned program rows or NOTE windows change loaded NOTE groups"
  return ⟨by
    rw [r.fileActual,actual seen] at predicted
    exact ⟨old,original,by simp [NoteFrame.check,predicted,same,bind,Except.bind,pure,Except.pure]⟩⟩
end Moved.NoteWindow
