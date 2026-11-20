import FinalNotes
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.UniformNotes

abbrev World := Nat × List LoadPages × List Nat
abbrev Row := Nat → Slot → Nat
def raw (v : View) (src : ByteArray) (o : Nat) : Row :=
  fun i => v.format.field src v.format.program (o+i*v.format.program.size)

instance : DecidableEq RuntimeNoteArea := fun a b => by
  cases a; cases b
  simp only [RuntimeNoteArea.mk.injEq]
  infer_instance

def sig (ws : List World) := ws.map fun w => (w.1,w.2.2.length)
def groups (ss : List (Nat × Nat)) (rs : RetainedNotes) : RoleNotes :=
  ss.map fun (page,count) => (page,List.replicate count rs)

structure Geometry (v : View) (size : Nat) (p : Row) (areas : List RuntimeNoteArea) where
  worlds : List World
  elected : phtWorlds v p .both = .ok worlds
  canonical : ∀ w ∈ worlds, ∀ o ∈ w.2.2, o = v.pht.pos
  bound : (Span.mk v.pht.pos v.pht.len).within size = true
  areasAt : ∀ w ∈ worlds, noteAreasIn v size p [w.2.1] = .ok areas

private theorem map_ok {f : α → Except String β} (xs : List α) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x (by simp),ih (fun a ha => h a (by simp [ha]))]
    rfl

theorem role_read {v : View} {src : ByteArray} {rows : RetainedNotes} (viewed : view src = .ok v)
    (geometry : Geometry v src.size (raw v src v.pht.pos) areas)
    (decode : areas.mapM (·.meanings v.format src) = .ok rows) :
    roleNotes src = .ok (groups (sig geometry.worlds) (rows.filter (!·.isEmpty))) := by
  unfold roleNotes visitNoteRoles
  rw [viewed]
  simp only [bind,Except.bind]
  change (do let ws ← phtWorlds v (raw v src v.pht.pos) .both; _) = _
  rw [geometry.elected]
  simp only [bind,Except.bind]
  unfold groups sig
  rw [List.map_map]
  apply map_ok
  intro w hw
  have uniform : (w.2.2.mapM fun o => do
      need ((Span.mk o v.pht.len).within src.size) "elected runtime program table outside file"
      let as : List RuntimeNoteArea ← noteAreasIn v src.size (raw v src o) [w.2.1]
      let vals : RetainedNotes ← as.mapM (fun (a : RuntimeNoteArea) => a.meanings v.format src)
      return vals.filter (fun (r : List NoteMeaning) => !r.isEmpty)) =
      .ok (List.replicate w.2.2.length (rows.filter (!·.isEmpty))) := by
    rw [← List.map_const' (b := rows.filter (!·.isEmpty)) (l := w.2.2)]
    apply map_ok
    intro o ho
    rw [geometry.canonical w hw o ho,geometry.areasAt w hw]
    simp [need,geometry.bound,decode,bind,Except.bind,pure,Except.pure]
  exact congrArg (fun z : Except String (List RetainedNotes) => z.bind (fun g => .ok (w.1,g))) uniform
end Patchelf.Research.UniformNotes
