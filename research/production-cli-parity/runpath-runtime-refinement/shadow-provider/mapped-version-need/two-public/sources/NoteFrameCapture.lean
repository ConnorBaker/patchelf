import NoteSelectors
import MappedElection

namespace Patchelf.Elf.ClassView.NoteSelectors
open StoredNeeded

private def success (x : Except String α) : Except String {a // x = .ok a} :=
  match x with | .ok x => .ok ⟨x,rfl⟩ | .error why => .error why

private def both {f g : α → Except String β}
    (check : ∀ x, Except String {y // f x = .ok y ∧ g x = .ok y}) :
    (xs : List α) → Except String {ys // xs.mapM f = .ok ys ∧ xs.mapM g = .ok ys}
  | [] => return ⟨[],rfl,rfl⟩
  | x :: xs => do
    let ⟨y,hy⟩ ← check x
    let ⟨ys,hys⟩ ← both check xs
    return ⟨y::ys,by rw [List.mapM_cons,hy.1,hys.1]; rfl,
                  by rw [List.mapM_cons,hy.2,hys.2]; rfl⟩

private def rows (v : View) (bs : ByteArray) (origin i : Nat) :=
  v.format.field bs v.format.program (origin+i*v.format.program.size)

private def program (v : View) (bs : ByteArray) (ws : Words) (origin : Nat) :
    Except String (PLift (∀ i ∈ List.range v.segments.size,
      rows v (emit bs ws) origin i = rows v bs origin i)) := do
  let reads := (List.range v.segments.size).map fun i =>
    Span.mk (origin+i*v.format.program.size) v.format.program.size
  if h : Licensed bs ws reads then return ⟨by
    intro i hi
    have mem : (⟨origin+i*v.format.program.size,v.format.program.size⟩ : Span) ∈ reads :=
      List.mem_map.mpr ⟨i,hi,rfl⟩
    have fit := (h.2 _ mem).1
    funext k
    unfold rows
    rw [← Format.field_bytes _ (emit bs ws) _ _ (by simpa using fit),
        ← Format.field_bytes _ bs _ _ fit,emit_read h mem]⟩
  throw "repair changes a program table read by a NOTE role"

private def role (v : View) (src : ByteArray) (ls : List LoadPages) (o : Nat) :
    Except String RetainedNotes := do
  need ((Span.mk o v.pht.len).within src.size) "elected runtime program table outside file"
  let areas ← noteAreasIn v src.size (rows v src o) [ls]
  return (← areas.mapM (·.meanings v.format src)).filter (!·.isEmpty)

private def atOrigin (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (o : Nat) :
    Except String {result // role v src ls o = .ok result ∧ role v (emit src ws) ls o = .ok result} := do
  let ⟨_,fit⟩ ← success (need ((Span.mk o v.pht.len).within src.size) "elected runtime program table outside file")
  let ⟨p⟩ ← program v src ws o
  let ⟨areas,ha⟩ ← success (noteAreasIn v src.size (rows v src o) [ls])
  if h : Licensed src ws (areas.map RuntimeNoteArea.area) then
    let ⟨notes,hn⟩ ← success (areas.mapM (·.meanings v.format src))
    have frame (as : List RuntimeNoteArea) (sub : ∀ a ∈ as, a ∈ areas) :
        as.mapM (·.meanings v.format (emit src ws)) = as.mapM (·.meanings v.format src) := by
      induction as with
      | nil => rfl
      | cons a as ih =>
        have win := emit_read h (List.mem_map.mpr ⟨a,sub a (by simp),rfl⟩)
        have read : a.meanings v.format (emit src ws) = a.meanings v.format src := by
          simp only [RuntimeNoteArea.meanings,win]
        rw [List.mapM_cons,List.mapM_cons,read,ih (fun b hb => sub b (by simp [hb]))]
    have newAreas := (areas_eq v src.size _ _ [ls] p).trans ha
    return ⟨notes.filter (!·.isEmpty),
      by simp [role,fit,ha,hn,Bind.bind,Except.bind,pure,Except.pure],
      by simp [role,emit_size,fit,newAreas,frame areas (fun _ h => h),hn,Bind.bind,Except.bind,pure,Except.pure]⟩
  throw "repair changes a NOTE area elected by a loader"

private abbrev World := Nat × List LoadPages × List Nat
private def world (v : View) (src : ByteArray) (w : World) : Except String (Nat × List RetainedNotes) := do
  return (w.1,← w.2.2.mapM (role v src w.2.1))

private theorem read (src : ByteArray) (v : View) (worlds : List World) (hv : view src = .ok v)
    (hw : phtWorlds v (rows v src v.pht.pos) .both = .ok worlds) :
    roleNotes src = worlds.mapM (world v src) := by
  unfold roleNotes visitNoteRoles
  rw [hv]
  change (do let ws ← phtWorlds v (rows v src v.pht.pos) .both
             ws.mapM (world v src)) = _
  rw [hw]; rfl

local instance : DecidableEq Format := fun ⟨a,b⟩ ⟨c,d⟩ =>
  if h : a = c ∧ b = d then isTrue (by simp_all) else isFalse (by simp_all)

def capture (src : ByteArray) (ws : Words) : Except String {ns : RoleNotes //
    roleNotes src = .ok ns ∧ roleNotes (emit src ws) = .ok ns} := do
  let ⟨v,hv⟩ ← success (view src)
  let ⟨f,hf⟩ ← success (identify src)
  let ⟨worlds,hw⟩ ← success (phtWorlds v (rows v src v.pht.pos) .both)
  let ⟨p⟩ ← program v src ws v.pht.pos
  if h : f = v.format ∧ Licensed src ws (MappedElection.support src v) then
    let ⟨out,bothRead⟩ ← both (f := world v src) (g := world v (emit src ws)) (fun w => do
      let ⟨groups,s,t⟩ ← both (atOrigin v src ws w.2.1) w.2.2
      return ⟨(w.1,groups),by simp [world,s,Bind.bind,Except.bind,pure,Except.pure],
                           by simp [world,t,Bind.bind,Except.bind,pure,Except.pure]⟩) worlds
    have sel := (MappedElection.selectors src ws v (h.1 ▸ hf) hv h.2).1
    have same := (worlds_eq v _ _ .both p).trans hw
    return ⟨out,(read src v worlds hv hw).trans bothRead.1,
      (read (emit src ws) v worlds sel same).trans bothRead.2⟩
  throw "repair alters NOTE election geometry"

end Patchelf.Elf.ClassView.NoteSelectors
#print axioms Patchelf.Elf.ClassView.NoteSelectors.capture
