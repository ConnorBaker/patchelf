import NoteMemoryView
import Patchelf.Elf.ClassPlacement
import Patchelf.Elf.ClassViewFrame

namespace Patchelf.Elf.ClassView.MappedElection
open StoredNeeded

def nominalRows (v : View) : List Span :=
  (List.range v.segments.size).map fun i => ⟨v.phBase i,v.format.program.size⟩

/-- Source data only. The header table interpreter and Linux loader elect distinct supports. -/
def support (src : ByteArray) (v : View) : List Span :=
  DormantFrame.footprint src v.format ++
  [⟨0,16⟩,v.format.header.locate .machine 0] ++ nominalRows v

theorem program_field (v : View) (src : ByteArray) (ws : Words)
    (h : Licensed src ws (support src v)) (i : Nat) (hi : i < v.segments.size) :
    v.format.field (emit src ws) v.format.program (v.phBase i) =
      v.format.field src v.format.program (v.phBase i) := by
  have mem : (⟨v.phBase i,v.format.program.size⟩ : Span) ∈ support src v := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have fit := (h.2 _ mem).1
  funext k
  rw [← Format.field_bytes _ (emit src ws) _ _ (by simpa using fit),
      ← Format.field_bytes _ src _ _ fit, emit_read h mem]

theorem selectors (src : ByteArray) (ws : Words) (v : View)
    (identified : identify src = .ok v.format) (selected : view src = .ok v)
    (h : Licensed src ws (support src v)) :
    view (emit src ws) = .ok v ∧ v.i386Pages (emit src ws) = v.i386Pages src ∧
    ∀ layers, v.i386ProgramRoles (emit src ws) layers = v.i386ProgramRoles src layers := by
  have viewEq := DormantFrame.view_emit_footprint src ws v.format identified
    ⟨h.1,fun s hs => h.2 s (by simp [support,hs])⟩
  have idBytes := emit_read h (s := (⟨0,16⟩ : Span)) (by simp [support])
  have abi := congrArg (fun a : ByteArray => a[7]?) idBytes
  change ((emit src ws).extract 0 16)[7]? = (src.extract 0 16)[7]? at abi
  simp only [DormantFrame.extract_at _ 0 16 7 (by decide), Nat.zero_add] at abi
  have machine := DormantFrame.read_licensed src ws _ h _ (by
    simp [support] : v.format.header.locate .machine 0 ∈ support src v) v.format
  have linux : v.linuxI386 (emit src ws) = v.linuxI386 src := by
    unfold View.linuxI386
    rw [show v.format.field (emit src ws) v.format.header 0 .machine = _ from machine,abi]
    rfl
  have row (i : Nat) (hi : i ∈ List.range v.segments.size) :=
    program_field v src ws h i (List.mem_range.mp hi)
  refine ⟨viewEq.trans selected, ?_, ?_⟩
  · let old := fun i => v.format.field src v.format.program (v.phBase i)
    let new := fun i => v.format.field (emit src ws) v.format.program (v.phBase i)
    have filt : List.filter (fun i => new i .kind == 1) (List.range v.segments.size) =
        List.filter (fun i => old i .kind == 1) (List.range v.segments.size) :=
      List.filter_congr fun i hi => congrArg (fun p : Slot → Nat => p .kind == 1) (row i hi)
    have mapped := List.map_congr_left (l := List.filter (fun i => old i .kind == 1)
      (List.range v.segments.size)) (f := fun i => loadPages 4096 (new i))
      (g := fun i => loadPages 4096 (old i)) (fun i hi =>
        congrArg (loadPages 4096) (row i (List.mem_filter.mp hi).1))
    simp only [View.i386Pages,linux]
    simp only [old,new] at filt mapped
    rw [filt,mapped]
  · intro layers
    unfold View.i386ProgramRoles
    rw [List.map_congr_left row,emit_size]
end Patchelf.Elf.ClassView.MappedElection
#print axioms Patchelf.Elf.ClassView.MappedElection.selectors
